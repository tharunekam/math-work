'use strict';
const P=require('../six-higher-model-nine-projection.js'),{diffZ,prodZ,gcdZ,divZ,primitiveZ,gbig}=P;
const c=n=>n?[BigInt(n)]:[],T=[0n,1n],one=c(1),two=c(2),zero=[];
const neg=p=>p.map(x=>-x),add=(a,b)=>diffZ(a,neg(b)),sub=diffZ,mul=prodZ,scale=(p,k)=>p.map(x=>x*BigInt(k)),sq=p=>mul(p,p);
const row=(a=[],u=[],v=[])=>[a,u,v],plus=(a,b)=>a.map((v,i)=>add(v,b[i])),minus=(a,b)=>a.map((v,i)=>sub(v,b[i])),times=(a,p)=>a.map(v=>mul(v,p));
const key=p=>p.map(a=>a.join(',')).join('|'),pkey=p=>p.join(',');
function primitive(v){
 const g=v.reduce((a,b)=>a.length===1?a:gcdZ(a,b),[]);if(g.length>1)v=v.map(p=>divZ(p,g));
 let k=v.flat().reduce(gbig,0n);if(!k)return v;const sign=(v.find(p=>p.length).at(-1)<0n?-k:k);return v.map(p=>p.map(a=>a/sign));
}
function charts(){
 const h=sq(T),O=[c(4),scale(h,4),sq(sub(one,T)),sq(add(one,T))].map(p=>row(p)),out=[];
 function make(name,U,V,ext){const a=plus(U,row(one)),b=plus(U,row(h)),s=[plus(a,V),minus(a,V),plus(b,times(V,T)),minus(b,times(V,T))],K=[...new Map([...O,...s,...ext].map(l=>[key(l),l])).values()];if(K.length!==8)throw Error(name);out.push({name,K});}
 make('four',row([],one),row([],[],one),[]);
 for(let j=0;j<4;j++){const q=O[j][0];make('outer'+j,row(sub(q,one),one),row([],one),[row([],[],one)]);make('inner'+j,row(sub(q,h),T),row([],one),[row([],[],one)]);}
 for(const sg of [1,-1])make('bisector'+sg,row([],one),row(add(one,scale(T,sg))),[row([],[],one)]);
 return out;
}
function cross(a,b){const minor=(p,q)=>sub(mul(a[p],b[q]),mul(a[q],b[p]));
 // homogeneous numeral representation (U numerator, V numerator, denominator).
 return [minor(2,0),minor(0,1),minor(1,2)];}
const evalAt=(w,p)=>add(add(mul(w[0],p[2]),mul(w[1],p[0])),mul(w[2],p[1]));
function makeBank(z){
 const {K}=z,critical=new Map(),lines=new Map(),points=new Map(),free=[];
 function addCritical(p){if(p.length>1){const k=primitiveZ(p);critical.set(pkey(k),k);}}
 function meaningful(q){const v=K.map(a=>evalAt(a,q));return v.every(a=>a.length)&&new Set(v.map(pkey)).size===8;}
 function insertPoint(q,w){
  if(!meaningful(q))return;const p=primitive(q),id=key(p);
  if(!points.has(id))points.set(id,{p,words:new Map()});if(w)points.get(id).words.set(w.join(),w);
 }
 function insertLine(l,w){
  const p=primitive(l),id=key(p),array=[row([]),...K];for(let i=0;i<array.length;i++)for(let j=0;j<i;j++)if(key(primitive(minus(array[i],array[j])))===id)return;
  if(!lines.has(id))lines.set(id,{l:p,words:new Map()});lines.get(id).words.set(w.join(),w);
 }
 for(let a=0;a<8;a++)for(let b=a+1;b<8;b++)for(let y=0;y<8;y++)for(let j=0;j<8;j++)if(y!==j){
  const e=minus(minus(plus(K[a],K[b]),plus(K[y],K[j])),row(scale(sub(one,sq(T)),2))),g=minus(minus(K[y],K[j]),times(minus(K[a],K[b]),T)),w=[a,b,y,j];
  const q=cross(e,g);for(const v of [...e,...g,...q])addCritical(v);
  if(q[2].length){insertPoint(q,w);continue;}
  if(q[0].length||q[1].length)continue;
  const L=e[1].length||e[2].length?e:g;if(L[1].length||L[2].length){insertLine(L,w);continue;}
  if(!e[0].length&&!g[0].length)free.push(w);
 }
 const ls=[...lines.values()];for(let i=0;i<ls.length;i++)for(let j=0;j<i;j++){const q=cross(ls[i].l,ls[j].l);for(const a of q)addCritical(a);if(q[2].length)insertPoint(q,null);}
 for(const s of points.values()){for(const w of free)s.words.set(w.join(),w);for(const l of ls){const val=evalAt(l.l,s.p);if(val.length)addCritical(val);else for(const [k,w]of l.words)s.words.set(k,w);}}
 return {K,points:[...points.values()],lines:ls,free,critical,addCritical};
}
module.exports={c,T,one,two,neg,add,sub,mul,scale,sq,key,pkey,primitive,charts,cross,evalAt,makeBank};