'use strict';
const {int,S,frac,plus,minus,neg,times,over,radical}=require('./six-higher-model-nine-real-census.js'),{square,divide,dist}=require('./six-higher-model-one-real-intervals.js'),{core}=require('./five-circular-eight-three-real-populations.js'),{physicalBatch}=require('./five-high-models/physical-intervals.js');
const {repeatKernel}=require('./five-circular-eight-three-repeated-projection.js'),{permutationRecords}=require('./five-circular-eight-three-permutation-moving.js'),{gradeTrace}=require('./five-circular-eight-three-fixed-bernstein.js'),{exactTails}=require('./five-circular-eight-three-fixed-exact-tails.js');
const {gcdV}=require('./six-higher-model-one-reflected-spokes.js'),{divRows}=require('./six-higher-model-three-step-projection.js');
const div=(a,b)=>b[0]>0n?divide(a,b):b[1]<0n?neg(divide(a,neg(b))):null,sub=(a,b)=>a.map((x,i)=>minus(x,b[i])),scale=(a,b)=>a.map(x=>times(x,b)),dot=(a,b)=>plus(times(a[0],b[0]),times(a[1],b[1])),det=(a,b)=>minus(times(a[0],b[1]),times(a[1],b[0]));
function geometry(_,T){const co=frac(T,2n),P=[co,radical(minus(int(1),square(co)))];return (Q,B,ids)=>{if(Q.some(t=>t[1]-t[0]>S/(1n<<15n)))return {};const c=core(P,Q),A=c.pins,u=sub(A[1],A[0]),v=sub(A[2],A[0]),t=sub(A[3],A[0]),den=det(u,v);let upper=0;
 for(const id of ids){const w=B.records[id].word,x=sub(A[w[1]],A[w[0]]),y=sub(A[w[2]],A[w[0]]),z=sub(A[w[3]],A[w[0]]),M=x.map((_,k)=>[div(minus(times(v[1],x[k]),times(u[1],y[k])),den),div(minus(times(u[0],y[k]),times(v[0],x[k])),den)]);if(M.flat().some(e=>!e))return {};
 const h=M.map((col,k)=>minus(dot(t,col),z[k])),n=[neg(h[1]),h[0]],len=radical(plus(square(n[0]),square(n[1])));if(!len)return {};const s=div(int(1),len);if(!s)return {};
 for(const e of [s,neg(s)]){const R=scale(n,e),X=[0,1].map(j=>plus(times(M[0][j],R[0]),times(M[1][j],R[1]))),mov=A.map(a=>dist(a,R));if(!w.every((k,i)=>over(dist(X,A[i]),mov[k]))||![...c.H,...mov].some(h=>over(h,dist(X,R))))continue;const p=c.population(R);if(p===null||p>=12)return {};upper=Math.max(upper,p);}}
 return {upper};};}
function bank(){const B=repeatKernel(permutationRecords),cache=new Map();function norm(id){if(cache.has(id))return cache.get(id);let q=B.seed(id);if(q.length>1){const g=gcdV(q,q.slice(1).map((v,i)=>v.map(x=>x*BigInt(i+1))));if(g.length>1){q=divRows(q,g);if(!q)throw Error('inexact norm division');}}cache.set(id,q);return q;}return {B,norm};}
function direct(b,r,i){return gradeTrace(b,r,i,37,3000,null,geometry);}
function grade(hosts,fields,maxDepth=40){return physicalBatch(0,hosts.map(h=>({realBoxes:h.realRoots.map(t=>t.join(','))})),fields.map(r=>({i:r.index,scale:r.scale,survivor:r.joined.filter(f=>f.wild.length||f.atoms.length)})),maxDepth,{bank:bank().B,min:1,geometry});}
function exact(b,r,d){return exactTails(b.B,r,d,grade);}
module.exports={bank,direct,exact};
