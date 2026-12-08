'use strict';
const {S,int,frac,plus,minus,neg,twice,times,over,radical}=require('./six-higher-model-nine-real-census.js'),{zadd,zmul,dist,square,divide}=require('./six-higher-model-one-real-intervals.js'),{core}=require('./five-circular-eight-three-real-populations.js'),{physicalBatch}=require('./five-high-models/physical-intervals.js');
const {mixedAxisObservers}=require('./five-circular-eight-three-mixed-axis.js'),{squarefreeSecondAngle}=require('./five-circular-squarefree-second-angle.js'),{gradeTrace}=require('./five-circular-eight-three-fixed-bernstein.js'),{exactTails}=require('./five-circular-eight-three-fixed-exact-tails.js');
const dot=(a,b)=>plus(times(a[0],b[0]),times(a[1],b[1])),scale=(a,v)=>a.map(x=>times(x,v));
function geometry(_,T){const co=frac(T,2n),P=[co,radical(minus(int(1),square(co)))];return (Q,B,ids)=>{if(Q.some(t=>t[1]-t[0]>S/(1n<<15n)))return {};const C=core(P,Q),A=C.pins,dir=zadd(A[0],A[2]),b=plus(square(dir[0]),square(dir[1]));if(b[0]<=0n)return {};let upper=0;
 for(const id of ids){const [part,mode,h,c,d]=B.records[id].word,fixed=mode?1:0,j=mode?0:1,l=3,u=dot(dir,A[fixed]),v=radical(minus(square(u),times(b,minus(int(1),C.H[h]))));if(!v)continue;
 for(const z of [v,neg(v)]){const X=scale(dir,divide(plus(u,z),b));if(mode===2&&!over(dist(X,A[3]),C.H[c]))continue;const target=mode===2?d:c,dc=dist(X,A[j]),ca=minus(int(1),frac(dc,2n)),si=radical(minus(int(1),square(ca)));if(!si)continue;
 for(const q of [si,neg(si)]){const R=zmul(A[target],[ca,q]),mov=A.map(a=>dist(a,R));if(mode!==2&&!over(dist(X,A[l]),mov[d]))continue;if(![...C.H,...mov].some(a=>over(a,dist(X,R))))continue;const n=C.population(R);if(n===null||n>=12)return {};upper=Math.max(upper,n);}}}return {upper};};}
function bank(){const B=mixedAxisObservers(),cache=new Map();return {B,norm:id=>{if(!cache.has(id)){const s=B.seed(id);if(s===null)throw Error('ungraded identically zero seed '+id);cache.set(id,squarefreeSecondAngle(s));}return cache.get(id);}};}
function direct(b,r,index){return gradeTrace(b,r,index,37,3000,null,geometry);}
function grade(hosts,fields,maxDepth=40){return physicalBatch(0,hosts.map(h=>({realBoxes:h.realRoots.map(t=>t.join(','))})),fields.map(r=>({i:r.index,scale:r.scale,survivor:r.joined.filter(f=>f.wild.length||f.atoms.length)})),maxDepth,{bank:bank().B,min:1,geometry});}
function exact(b,r,d){return exactTails(b.B,r,d,grade);}
module.exports={bank,direct,exact};
