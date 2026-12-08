'use strict';
const P=require('../six-higher-model-nine-projection.js');
const {primitiveZ,gcdZ,divZ,prodZ,diffZ,gbig}=P;
const trim=p=>{while(p.length&&!p.at(-1))p.pop();return p;};
function rational(n,d=[1n]){
 n=trim(n);d=trim(d);if(!d.length)throw Error('zero symbolic denominator');if(!n.length)return [[],[1n]];
 const g=gcdZ(n,d);if(g.length>1){n=divZ(n,g);d=divZ(d,g);}let k=[...n,...d].reduce(gbig,0n);if(d.at(-1)<0n)k=-k;return [n.map(x=>x/k),d.map(x=>x/k)];
}
const c=n=>rational(n?[BigInt(n)]:[]),t=rational([0n,1n]),neg=a=>[a[0].map(x=>-x),a[1]],sub=(a,b)=>rational(diffZ(prodZ(a[0],b[1]),prodZ(b[0],a[1])),prodZ(a[1],b[1])),plus=(a,b)=>sub(a,neg(b)),mul=(a,b)=>rational(prodZ(a[0],b[0]),prodZ(a[1],b[1])),div=(a,b)=>rational(prodZ(a[0],b[1]),prodZ(a[1],b[0])),sq=a=>mul(a,a),key=a=>a[0].join(',')+'/'+a[1].join(',');
const pins=[c(-1),neg(t),t,c(1)],old=[c(4),mul(c(4),sq(t)),sq(sub(c(1),t)),sq(plus(c(1),t))];
function lowBank(){
 const rows=new Map(),known=new Set(old.map(key));
 function add(x,h){
  if(!x[0].length||!h[0].length)return;
  // Use one representative of x and -x; both signs of y are recovered later.
  if(x[0].at(-1)<0n)x=neg(x);
  const id=key(x)+'|'+key(h);if(rows.has(id))return;
  const values=pins.map(p=>plus(sq(sub(x,p)),h)),fresh=values.filter(v=>!known.has(key(v)));
  const extras=[...new Map(fresh.map(e=>[key(e),e])).values()];if(extras.length>2)throw Error('not low');
  rows.set(id,{x,h,values,extras});
 }
 for(let i=0;i<4;i++)for(let j=0;j<i;j++){
  for(const A of old)for(const B of old){
   const x=div(plus(sub(sq(pins[j]),sq(pins[i])),sub(A,B)),mul(c(2),sub(pins[j],pins[i])));
   add(x,sub(A,sq(sub(x,pins[i]))));}
  const x=div(plus(pins[i],pins[j]),c(2));
  for(const a of pins)for(const L of old)add(x,sub(L,sq(sub(x,a))));
 }
 return [...rows.values()];
}
function genericTriple(rows){
 const triples=[];for(let i=0;i<rows.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
  const E=[...new Set([i,j,k].flatMap(n=>rows[n].extras.map(key)))];if(E.length<=4)triples.push({ids:[i,j,k],extra:E});}
 return triples;
}
module.exports={rational,c,t,neg,sub,plus,mul,div,sq,key,pins,old,lowBank,genericTriple};