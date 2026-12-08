'use strict';
const {S,int,frac,minus,neg,over,radical}=require('./six-higher-model-nine-real-census.js'),{zadd,zmul,zbar,dist,square}=require('./six-higher-model-one-real-intervals.js'),{core}=require('./five-circular-eight-three-real-populations.js'),{physicalBatch}=require('./five-high-models/physical-intervals.js');
const {reflectedCoreObservers}=require('./five-circular-eight-three-reflected-core.js'),{gradeTrace}=require('./five-circular-eight-three-fixed-bernstein.js'),{exactTails}=require('./five-circular-eight-three-fixed-exact-tails.js'),{gcdV}=require('./six-higher-model-one-reflected-spokes.js'),{divRows}=require('./six-higher-model-three-step-projection.js');
function geometry(_,T){const co=frac(T,2n),P=[co,radical(minus(int(1),square(co)))];return (Q,B,ids)=>{if(Q.some(t=>t[1]-t[0]>S/(1n<<15n)))return {};const C=core(P,Q),A=C.pins;let upper=0;for(const id of ids){const [mode,c,d]=B.records[id].word,[a,b,t,v]=mode?[0,2,1,3]:[0,1,2,3],X=zadd(A[a],A[b]).map((f,j)=>minus(f,zmul(zmul(A[a],A[b]),zbar(A[t]))[j])),dc=dist(X,A[t]),dd=dist(X,A[v]),x=minus(int(1),frac(dc,2n)),y=radical(minus(int(1),square(x)));if(!y)continue;
 for(const s of [y,neg(y)]){const R=zmul(A[c],[x,s]),mov=A.map(p=>dist(p,R));if(!over(dd,mov[d])||![...C.H,...mov].some(h=>over(h,dist(X,R))))continue;const pop=C.population(R);if(pop===null||pop>=12)return {};upper=Math.max(upper,pop);}}
 return {upper};};}
function bank(){const B=reflectedCoreObservers(),cache=new Map();function norm(id){if(cache.has(id))return cache.get(id);let q=B.seed(id);if(q.length>1){const g=gcdV(q,q.slice(1).map((v,i)=>v.map(x=>x*BigInt(i+1))));if(g.length>1){q=divRows(q,g);if(!q)throw Error('inexact norm division');}}cache.set(id,q);return q;}return {B,norm};}
function direct(b,r,index){return gradeTrace(b,r,index,37,3000,null,geometry);}
function grade(hosts,fields,maxDepth=40){return physicalBatch(0,hosts.map(h=>({realBoxes:h.realRoots.map(t=>t.join(','))})),fields.map(r=>({i:r.index,scale:r.scale,survivor:r.joined.filter(f=>f.wild.length||f.atoms.length)})),maxDepth,{bank:bank().B,min:1,geometry});}
function exact(b,r,d){return exactTails(b.B,r,d,grade);}
module.exports={bank,direct,exact};
