/* Norms of all fresh-spoke coincidences on the generic height banks. */
'use strict';
const {gcdZ,primitiveZ,divZ,prodZ,diffZ}=require('../six-higher-model-nine-projection.js');
const {add,sq,sc,fixed}=require('./rectangular-vertical.js');
const {grade,radical,key}=require('./five-height-generic.js');
function sf(q){q=primitiveZ(q);if(q.length<=1)return q;return divZ(q,gcdZ(q,q.slice(1).map((x,i)=>x*BigInt(i+1))));}
function read(k){const [num,den]=k.split('/'),arr=z=>z?z.split(',').map(BigInt):[];return [...num.split(':').map(arr),arr(den)];}
function norm(x,y){
 const [a,b,r,d]=x,[c,e,t,f]=y,g=diffZ(prodZ(a,f),prodZ(c,d)),u=prodZ(b,f),v=sc(prodZ(e,d),-1);
 if(r.join()===t.join())return sf(diffZ(sq(g),prodZ(sq(add(u,v)),r)));
 if(!r.length)return sf(diffZ(sq(g),prodZ(sq(v),t)));
 if(!t.length)return sf(diffZ(sq(g),prodZ(sq(u),r)));
 const a2=sq(g),b2=prodZ(sq(u),r),c2=prodZ(sq(v),t);
 return sf(diffZ(sq(diffZ(add(a2,b2),c2)),sc(prodZ(a2,b2),4)));
}
function supports(h,bank=null,details=false){
 if(!bank)bank=grade(h,true).sites;
 const rows=[[-2,0],[0,0],[2,0],[h-2,1],[h,1],[h+2,1]];
 const old=new Set(rows.flatMap(([x,y],i)=>rows.slice(0,i).map(([v,w])=>key(primitiveSquared(x-v,y-w),[],[],[1n]))));
 function primitiveSquared(a,b){const p=[BigInt(a*a),BigInt(b*b)];if(!p[1])p.pop();if(!p.at(-1))p.pop();return p;}
 const keys=[...new Set([...old,...bank.flatMap(s=>s.fresh)])];
 const set=new Map(),byDegree={},pairs=new Map();for(let j=0;j<keys.length;j++)for(let i=0;i<j;i++){
   const n=norm(read(keys[i]),read(keys[j]));if(!n.length)throw Error('unexpected identical generic labels');
   if(n.length>1){const k=n.join();set.set(k,n);if(!pairs.has(k))pairs.set(k,[]);pairs.get(k).push([i,j]);}
 }
 for(const p of set.values())byDegree[p.length-1]=(byDegree[p.length-1]||0)+1;
 return {h,...(details?{keys,pairs,old}:{}),distinctLabels:keys.length,byDegree,polynomials:[...set.values()].map(p=>p.map(String))};
}
module.exports={sf,read,norm,supports};
if(require.main===module)for(const h of [0,1])console.log(JSON.stringify(supports(h)));
