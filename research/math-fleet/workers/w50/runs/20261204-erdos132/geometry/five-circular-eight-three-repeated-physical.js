'use strict';
const {S,int,frac,plus,minus,neg,twice,times,over,radical}=require('./six-higher-model-nine-real-census.js');
const {divide,square,dist}=require('./six-higher-model-one-real-intervals.js');
const {core}=require('./five-circular-eight-three-real-populations.js');
const {physicalBatch}=require('./five-high-models/physical-intervals.js');
const {repeatKernel}=require('./five-circular-eight-three-repeated-projection.js');
const div=(a,b)=>b[0]>0n?divide(a,b):b[1]<0n?neg(divide(a,neg(b))):null,add=(a,b)=>a.map((x,i)=>plus(x,b[i])),sub=(a,b)=>a.map((x,i)=>minus(x,b[i])),scale=(a,b)=>a.map(x=>times(x,b)),dot=(a,b)=>plus(times(a[0],b[0]),times(a[1],b[1])),det=(a,b)=>minus(times(a[0],b[1]),times(a[1],b[0]));
function geometry(_,T){const c=frac(T,2n),P=[c,radical(minus(int(1),square(c)))];return (Q,B,ids)=>{if(Q.some(t=>t[1]-t[0]>S/(1n<<15n)))return {};const C=core(P,Q),A=C.pins;let upper=0;
 for(const id of ids){const [i,j,b0,b1,b2]=B.records[id].word,dir=add(A[i],A[j]),M=dot(dir,sub(A[1-i],A[i])),N=dot(dir,sub(A[5-j],A[i])),v=sub(A[b1],A[b0]),w=sub(A[b2],A[b0]),den=det(v,w),x=div(minus(times(M,w[1]),times(N,v[1])),den),y=div(minus(times(N,v[0]),times(M,w[0])),den);if(!x||!y)return {};
 const Z=[x,y],len=radical(plus(square(x),square(y)));if(!len)return {};const tau=div(int(1),len);if(!tau)return {};
 for(const t of [tau,neg(tau)]){const X=scale(dir,t),R=scale(Z,t),mov=A.map(a=>dist(a,R)),h=[...C.H,...mov];if(!over(dist(X,A[i]),mov[b0])||!over(dist(X,A[1-i]),mov[b1])||!over(dist(X,A[5-j]),mov[b2])||!h.some(a=>over(a,dist(X,R))))continue;const pop=C.population(R);if(pop===null||pop>=12)return {};upper=Math.max(upper,pop);}}
 return {upper};};}
function grade(hosts,fields,maxDepth=40){const bank=repeatKernel(),rows=fields.map(r=>({i:r.index,scale:r.scale,survivor:r.joined.filter(t=>t.atoms.length||t.wild.length)}));return physicalBatch(0,hosts.map(q=>({realBoxes:q.realRoots.map(t=>t.join(','))})),rows,maxDepth,{bank,min:1,geometry});}
module.exports={geometry,grade};
