'use strict';
const {S,int,plus,minus,neg,times,frac,twice,over,radical}=require('./six-higher-model-nine-real-census.js');
const {square,divide,dist,zbar,zmul}=require('./six-higher-model-one-real-intervals.js');
const {physicalBatch}=require('./five-high-models/physical-intervals.js'),{core}=require('./five-circular-eight-three-real-populations.js'),{threeFixedSpokes}=require('./five-circular-eight-three-fixed-spokes.js');
const div=(a,b)=>b[0]>0n?divide(a,b):b[1]<0n?neg(divide(a,neg(b))):null;
function geometry(_,T){const c=frac(T,2n),P=[c,radical(minus(int(1),square(c)))];return (Q,B,ids)=>{if(Q.some(t=>t[1]-t[0]>S/(1n<<19n)))return {};const C=core(P,Q),pins=C.pins;let upper=0;
 for(const id of ids){const [a,b,k]=B.records[id].word,H=C.H,y=div(minus(H[b],H[a]),twice(twice(P[1])));if(!y)return {};const x=div(minus(frac(minus(H[k],H[a]),2n),times(minus(P[1],Q[1]),y)),minus(P[0],Q[0]));if(!x)return {};const X=[x,y];if(!over(dist(X,P),H[a])||!over(dist(X,zbar(P)),H[b])||!over(dist(X,Q),H[k]))continue;
 const d=dist(X,zbar(Q)),cs=minus(int(1),frac(d,2n)),ss=radical(minus(int(1),square(cs)));if(!ss)continue;for(const A of pins)for(const t of [ss,neg(ss)]){const R=zmul(A,[cs,t]),all=[...H,...pins.map(p=>dist(p,R))];if(!all.some(h=>over(h,dist(X,R))))continue;const n=C.population(R);if(n===null||n>=12)return {};upper=Math.max(upper,n);}}
 return {upper};};}
function grade(hosts,fields,maxDepth=42){const bank=threeFixedSpokes(),rows=fields.map(r=>({i:r.index,scale:r.scale,survivor:r.joined.filter(t=>t.atoms.length||t.wild.length)}));return physicalBatch(0,hosts.map(q=>({realBoxes:q.realRoots.map(t=>t.join(','))})),rows,maxDepth,{bank,min:1,geometry});}
module.exports={grade,geometry};