'use strict';
const Z=require('./high-symbolic.js'),P=require('../six-higher-model-nine-projection.js'),{pg,modp}=require('../six-higher-eight-pin-curve-sieve.js'),{real}=require('./low-projection.js');
const {add,sub,mul,sq,scale}=Z,prime=65521n,trim=p=>{while(p.length&&!p.at(-1))p.pop();return p;},red=p=>trim(p.map(v=>modp(Number(v%prime))));
const forbidden=[[0n,1n],[-1n,1n],[1n,1n],[-1n,3n],[1n,3n]];
function trimBoundary(p){for(const q of forbidden)while(p.length>1){const h=P.divZ(p,q);if(!h)break;p=h;}return p;}
function addCrossings(bank){
 const points=bank.points;let common=0;
 for(let i=0;i<points.length;i++)for(let j=0;j<i;j++){
  const a=points[i].p,b=points[j].p,p=trimBoundary(sub(mul(a[0],b[2]),mul(b[0],a[2]))),q=trimBoundary(sub(mul(a[1],b[2]),mul(b[1],a[2])));
  if(p.length===1||q.length===1)continue;if(!p.length&&!q.length)throw Error('repeated point section');
  if(!p.length||!q.length){bank.addCritical(p.length?p:q);common++;continue;}
  const m=red(p),n=red(q);if((m.length===p.length||n.length===q.length)&&pg(m,n).length===1)continue;
  const g=P.gcdZ(p,q);if(g.length>1){bank.addCritical(g);common++;}
 }
 return common;
}
function chartSupports(i){
 const z=Z.charts()[i],b=Z.makeBank(z),common=addCrossings(b),T=Z.T;let rich=0;
 for(const v of b.points)if(v.words.size>=3){rich++;const K=b.K.map(q=>Z.evalAt(q,v.p)),d=v.p[2];
  for(const [a,c]of v.words.values()){
   const X=sub(K[a],K[c]),N=scale(mul(d,sub(add(K[a],K[c]),scale(d,2))),8),XX=sq(X),H=sub(N,XX);
   for(const length of [XX,H,N])for(const h of K)b.addCritical(sub(scale(length,4),scale(mul(d,h),16)));
  }
 }
 if(b.free.length>=3||b.lines.some(q=>q.words.size+b.free.length>=3))throw Error('unprocessed generic line');
 const cells=new Map();for(const a of b.critical.values())for(const r of real(a)){const key=r.I.join();if(!cells.has(key)||cells.get(key).p.length>r.p.length)cells.set(key,r);}
 return {i,sections:b.points.length,lines:b.lines.length,common,rich,polynomials:b.critical.size,roots:[...cells.values()]};
}
module.exports={trimBoundary,addCrossings,chartSupports};