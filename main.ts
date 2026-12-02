import {readFileSync as readFile,writeFileSync as write,readdirSync as list,mkdirSync as mkdir} from 'node:fs';

const [V,N,D,R,U,A,C]='#VALUE! #NUM! #DIV/0! #REF! #NAME? #N/A #CIRC!'.split(' ').map(Symbol);
const type=v=>typeof v;
function check(v) {
 if (type(v)==='symbol') throw v;
 return v;
}
const finite=n=>Number.isFinite(n)?n:check(N);
const numeric=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?)\s*(%?)\s*$/i;
function num(v) {
 if (type(v)!=='string') return +v;
 const m=numeric.exec(v);
 if (!m) throw V;
 return +m[1]/(m[2]?100:1);
}
const truth=v=>v?'TRUE':'FALSE';
function bool(v) {
 if (type(v)==='string') {
  v=v.toUpperCase();
  return v==='TRUE'||v!=='FALSE'&&check(V);
 }
 return !!v;
}
function str(v) {
 if (type(v)==='number') return String(+v.toPrecision(15));
 return type(v)==='boolean'?truth(v):v??'';
}
const rank={number:0,string:1,boolean:2}, blanks=[0,'',false];
function cmp(a,b) {
 a??=blanks[rank[type(b)]]??0;
 b??=blanks[rank[type(a)]];
 const order=Math.sign(rank[type(a)]-rank[type(b)]);
 if (order) return order;
 if (type(a)==='string') {
  a=a.toLowerCase();
  b=b.toLowerCase();
 }
 return a<b?-1:a>b?1:0;
}
const compare={'=':2,'<>':5,'<':1,'>':4,'<=':3,'>=':6};
function binary(op,a,b) {
 if (op==='&') return str(a())+str(b());
 if (compare[op]) return !!(compare[op]&1<<cmp(a(),b())+1);
 const x=num(a()), y=num(b());
 if (op==='/'&&y===0) throw D;
 if (op==='^'&&!x&&y<=0) throw y?D:N;
 return finite(op==='+'?x+y:op==='-'?x-y:op==='*'?x*y:op==='/'?x/y:x**y);
}

const tokens=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/gy;
const prec=op=>compare[op]?1:['','&','+-','*/','^','%'].findIndex(s=>s.includes(op))+1;
const cell=s=>32*+s.slice(1)+s.charCodeAt(0)-65;
const bounds={IF:23,INDEX:23,MATCH:23,VLOOKUP:34,LEFT:12,RIGHT:12,LEN:11,DATE:33,YEAR:11,MONTH:11,DAY:11};
const date=n=>n>=61&&n<=2958465?n:check(N);
const ms=86400000;
let cache, forms;
const read=id=>cache[id]??(forms.has(id)?(cache[id]=safe(forms.get(id)[0])??0):null);
function safe(a) {
 try {return a();}
 catch(e) {if (type(e)!=='symbol') throw e; return e;}
}
function parse(s,links) {
 const ts=[...s.matchAll(tokens)];
 let i=0;
 const peek=()=>ts[i]?.[5];
 function atom() {
  const [,n,t,ref,word,op]=ts[i++];
  if (n) return ()=>+n;
  if (t) return ()=>t.slice(1,-1).replaceAll('""','"');
  if (ref) {
   const [a,b=a]=ref.replaceAll('$','').split(':').map(cell);
   const c=a%32,d=b%32,r=a>>5,s=b>>5;
   const p=32*Math.min(r,s)+Math.min(c,d);
   const get=()=>check(ref.includes(':')?V:read(p));
   get.box=[p,Math.abs(c-d)+1,Math.abs(r-s)+1];
   links.push(get.box);
   return get;
  }
  if (word) {
   const name=word.toUpperCase();
   if (peek()!=='(') return ()=>name==='TRUE'||name!=='FALSE'&&check(U);
   i++;
   const args=[];
   if (peek()!==')') do {args.push(expr(1));} while (peek()===','&&++i);
   i++;
   return ()=>call(name,args);
  }
  if (op==='+'||op==='-') {
   const a=atom();
   return ()=>op==='+'?a():-num(a());
  }
  const a=expr(1);
  i++;
  return a;
 }
 function expr(level) {
  let a=atom();
  while (prec(peek())>=level) {
   const op=ts[i++][5], left=a, right=op==='%'?null:expr(prec(op)+1);
   a=right?()=>binary(op,left,right):()=>num(left())/100;
  }
  return a;
 }
 return expr(1);
}
function* addresses([p,w,h]) {
 for (let r=0;r<h;r++) for (let c=0;c<w;c++) yield p+32*r+c;
}
const values=box=>Array.from(addresses(box),read);
const items=a=>a.box?values(a.box):[safe(a)];
function call(name,args) {
 const n=args.length, at=i=>args[i](), whole=i=>Math.trunc(num(at(i))), b=bounds[name];
 if (b&&(n<Math.floor(b/10)||n>b%10)) throw V;
 switch (name) {
  case 'IF': return bool(at(0))?at(1):n===3?at(2):false;
  case 'CONCAT': return args.flatMap(items).map(v=>str(check(v))).join('');
  case 'COUNT': return args.flatMap(a=>items(a).filter(v=>type(v)==='number'||
   !a.box&&(type(v)==='boolean'||type(v)==='string'&&numeric.test(v)))).length;
  case 'SUM': case 'AVERAGE': case 'MIN': case 'MAX': {
   const nums=[];
   for (const a of args) for (const v of items(a)) {
    if (type(check(v))==='number'||!a.box) nums.push(num(v));
   }
   if (name==='MIN'||name==='MAX')
    return nums.reduce((a,b)=>(name==='MIN'?b<a:b>a)?b:a,nums[0]??0);
   const sum=nums.reduce((a,b)=>a+b,0);
   return name==='SUM'?finite(sum):nums.length?finite(sum/nums.length):check(D);
  }
  case 'INDEX': case 'VLOOKUP': case 'MATCH': {
   const index=name==='INDEX', table=name==='VLOOKUP';
   const target=index?null:at(0)??check(A);
   const [start,w,h]=args[index?0:1].box??check(V);
   let row=index?whole(1):1, col=table||index&&n>2?whole(2):1;
   if (index&&n===2&&h===1&&w>1) [row,col]=[1,row];
   const mode=table?(n===4?+bool(at(3)):1):!index&&n===3?Math.sign(whole(2)):1;
   if (row<1||col<1) throw V;
   if (row>h||col>w) throw R;
   if (!index) {
    if (!table&&w>1&&h>1) throw A;
    row=0;
    for (const [i,v] of values([start,table?1:w,h]).entries()) {
     if (v===null||type(v)!==type(target)) continue;
     const order=cmp(v,target);
     if (!mode&&order) continue;
     if (order*mode>0) break;
     row=i+1;
     if (!mode) break;
    }
    if (!row) throw A;
   }
   return index||table?check(read(start+32*(row-1)+col-1)):row;
  }
  case 'LEN': return str(at(0)).length;
  case 'LEFT': case 'RIGHT': {
   const s=str(at(0)), k=n===2?whole(1):1;
   if (k<0) throw V;
   return name==='LEFT'?s.slice(0,k):k?s.slice(-k):'';
  }
  case 'DATE': {
   const y=whole(0), m=whole(1)-1, d=whole(2);
   if (y<1900||y>9999) throw N;
   const era=Math.floor(m/4800);
   return date(Date.UTC(y,m-era*4800,1)/ms+era*146097+25569+d-1);
  }
  case 'YEAR': case 'MONTH': case 'DAY': {
   const d=new Date((date(Math.floor(num(at(0))))-25569)*ms);
   return name==='YEAR'?d.getUTCFullYear():name==='MONTH'?d.getUTCMonth()+1:d.getUTCDate();
  }
  default: throw U;
 }
}

function solve(input) {
 cache=[];
 forms=new Map();
 for (const line of input.split('\n')) {
  if (!line) continue;
  const [ref,s]=line.split('\t'), id=cell(ref);
  if (s[0]==='=') {
   const links=[];
   forms.set(id,[parse(s.slice(1),links),links]);
  } else cache[id]=s[0]==="'"?s.slice(1):s==='TRUE'||s==='FALSE'?s==='TRUE':/^-?\d+(\.\d+)?$/.test(s)?+s:s;
 }
 for (const f of forms.values()) f[1]=f[1].flatMap(box=>[...addresses(box)]).filter(id=>forms.has(id));
 for (const [id,[,edges]] of forms) {
  const seen=new Set();
  const reaches=v=>v===id||!seen.has(v)&&seen.add(v)&&forms.get(v)[1].some(reaches);
  if (edges.some(reaches)) cache[id]=C;
 }
 return [...forms.keys()].map(id=>String.fromCharCode(65+id%32)+(id>>5)+'\t'+format(read(id))+'\n').join('');
}
const format=v=>v.description??(type(v)==='boolean'?truth(v):JSON.stringify(v));

const I=process.env.MAKEFUN_INPUT_DIR??'/input', O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for (const id of list(I)) {
 mkdir(O+'/'+id,{recursive:true});
 write(O+'/'+id+'/values.txt',solve(readFile(I+'/'+id+'/workbook.txt','utf8')));
}
write(O+'/status.txt','February 29, 1900 took a sick day.\n');
