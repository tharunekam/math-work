#!/usr/bin/env node
'use strict';
const {negativeBand}=require('./upper_tail_inverse_contours.js');
const {fullProfile}=require('./effective_signed_tail.js');
const assert=require('node:assert/strict'),fs=require('node:fs');
const abs=Math.abs,gcd=(a,b)=>b?gcd(b,a%b):abs(a),eg=(a,b)=>{if(!b)return[abs(a),Math.sign(a),0];const [d,u,v]=eg(b,a%b);return[d,v,u-Math.trunc(a/b)*v];};
const basis=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>+(i===j))),raw=(a,b)=>[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]],adj=a=>[a[3],-a[1],-a[2],a[0]],D=a=>[a[0],-a[1],-a[2],a[3]],canon=a=>a.find(Boolean)<0?a.map(x=>-x):a,det=a=>a[0]*a[3]-a[1]*a[2];
const dot=(a,b)=>a.reduce((z,x,i)=>z+x*b[i],0);
function hnf(rows){const T=rows.filter(v=>v.some(Boolean)).map(r=>r.slice());let k=0;
 for(let c=0;c<4;c++){let p=T.findIndex((r,i)=>i>=k&&r[c]!==0);if(p<0)continue;
 [T[p],T[k]]=[T[k],T[p]];
 for(let i=k+1;i<T.length;i++){if(!T[i][c])continue;const x=T[k],y=T[i],[g,u,v]=eg(x[c],y[c]);T[k]=x.map((t,j)=>u*t+v*y[j]);T[i]=x.map((t,j)=>-y[c]/g*t+x[c]/g*y[j]);}
 if(T[k][c]<0)T[k]=T[k].map(z=>-z);
 for(let i=0;i<k;i++){const q=Math.floor(T[i][c]/T[k][c]);T[i]=T[i].map((x,j)=>x-q*T[k][j]);}
 k++;}
 const V=T.slice(0,k);if(V.some(r=>r.some(x=>!Number.isSafeInteger(x))))throw Error('HNF overflow');return V;
}
const subs=(n,k)=>{if(k===0)return[[]];let a=[];for(let i=0;i<n;i++)for(const x of subs(i,k-1))a.push([...x,i]);return a;};
const detM=M=>M.length===0?1:M[0].reduce((s,x,j)=>s+(j%2?-1:1)*x*detM(M.slice(1).map(row=>row.filter((_,k)=>k!==j))),0);
function smith(V){const rk=V.length;if(!rk)return 1;function divisors(r){let g=0;for(const rows of subs(rk,r))for(const c of subs(4,r)){const t=detM(rows.map(i=>c.map(j=>V[i][j])));if(!Number.isSafeInteger(t))throw Error('minor overflow');g=gcd(g,t);}return g;}return divisors(rk)/divisors(rk-1);}
function bound(V){if(V.length===4)return smith(V);if(V.length!==3)return 0;const v=basis.map((_,j)=>(j%2?-1:1)*detM(V.map(r=>r.filter((_,i)=>i!==j))));return det(v)===0?smith(V)**2:0;}
function constraints(L,R){return[1,-1].map(e=>basis.map((_,j)=>basis.map((_,i)=>L[i][j]-e*R[i][j])));}
function signedSystems(A){let maxBound=0,maxCount=0,nodes=0,done=new Map();
 const set=new Set(A.map(a=>String(canon(a)))),b0=D(A[0]);
 const K=A.map(b=>canon(raw(b,adj(b0)))).filter(k=>A.every(a=>set.has(String(canon(raw(k,D(a)))))));
 const operators=x=>basis.map(g=>raw(g,x)),Al=A.map(operators);
 let spaces=[[]];const impose=O=>{const next=new Map;
 for(const V of spaces)for(const C of O){nodes++;const H=hnf(V.concat(C)),key=H.map(String).join(';');
 if(done.has(key)){maxBound=Math.max(maxBound,done.get(key));continue;}const n=bound(H);if(n){maxBound=Math.max(maxBound,n);done.set(key,n);}else next.set(key,H);}
 spaces=[...next.values()];maxCount=Math.max(maxCount,spaces.length);};
 impose(K.flatMap(k=>constraints(basis.map(D),operators(k))));
 for(const x of Al){if(!spaces.length)break;impose(Al.flatMap(y=>constraints(x.map(adj),y)));}
 return {maxBound,maxCount,nodes,survivors:spaces.length,dropped:done.size};
}
function componentSystem(A,B){let maxBound=0,count=0,nodes=0,remaining=0,shiftBound=0;const shifts=X=>{const set=new Set(X.map(a=>String(canon(a)))),b0=D(X[0]);return X.map(b=>canon(raw(b,adj(b0)))).filter(k=>{const Y=X.map(a=>raw(k,D(a)));shiftBound=Math.max(shiftBound,...Y.flatMap(a=>X.flatMap(b=>a.flatMap((x,i)=>[abs(x+b[i]),abs(x-b[i])]))));return Y.every(a=>set.has(String(canon(a))));});};const sA=shifts(A),sB=shifts(B);
 const done=new Map;
 for(const aa of A)for(const bb of B){
 const h=basis.map(x=>raw(adj(raw(x,aa)),adj(bb))),X=A.map(a=>basis.map(k=>raw(k,a))),Y=B.map(b=>h.map(k=>raw(k,b))),U=X.concat(Y);let spaces=[[]];
 function impose(opts){const next=new Map;for(const V of spaces)for(const O of opts){const H=hnf(V.concat(O)),k=H.map(String).join(';');nodes++;if(done.has(k)){maxBound=Math.max(maxBound,done.get(k));continue;}const d=bound(H);if(d){maxBound=Math.max(maxBound,d);done.set(k,d);}else next.set(k,H);}spaces=[...next.values()];count=Math.max(count,spaces.length);}
 impose(sA.flatMap(v=>constraints(basis.map(D),basis.map(k=>raw(k,v)))));
 impose(sB.flatMap(v=>constraints(h.map(D),h.map(k=>raw(k,v)))));
 for(const element of U){if(!spaces.length)break;impose(U.flatMap(y=>constraints(element.map(adj),y)));}
 remaining+=spaces.length;
 }return {maxBound,shiftBound,nodes,remaining,count};
}
function normalizedShiftBound(A){const p=D(A[0]),M=Math.max(...A.flatMap(a=>a.map(abs)));let worst=0;
 for(const a of A){const k=canon(raw(a,adj(p)));for(const b of A){const q=raw(k,D(b));worst=Math.max(worst,...q.map(x=>abs(x)+M));}}
 return worst;}
const actual=[],shifts=[];
for(let u=16;u<=23;u++){const X=negativeBand(u);let limit=0,states=0,nodes=0,dropped=0,alive=0,smax=0;
 for(const A of X){const z=signedSystems(A);smax=Math.max(smax,normalizedShiftBound(A));limit=Math.max(limit,z.maxBound);states=Math.max(states,z.maxCount);nodes+=z.nodes;dropped+=z.dropped;alive+=z.survivors;}
 actual.push({u,c:X.length,bound:limit,states,ns:nodes,dr:dropped,alive});shifts.push(smax);}
assert.deepEqual(actual,[{"u":16,"c":8,"bound":8,"states":2,"ns":1552,"dr":194,"alive":0},{"u":17,"c":4,"bound":6,"states":3,"ns":1232,"dr":152,"alive":0},{"u":18,"c":32,"bound":10,"states":4,"ns":10504,"dr":848,"alive":0},{"u":19,"c":10,"bound":12,"states":3,"ns":3668,"dr":410,"alive":0},{"u":20,"c":126,"bound":16,"states":4,"ns":44332,"dr":3363,"alive":0},{"u":21,"c":42,"bound":16,"states":3,"ns":16296,"dr":1856,"alive":0},{"u":22,"c":544,"bound":18,"states":4,"ns":224784,"dr":15486,"alive":0},{"u":23,"c":152,"bound":25,"states":3,"ns":64796,"dr":7273,"alive":0}]);assert.deepEqual(shifts,[22,16,46,36,87,72,168,143]);
const minor=[];for(const u of [16,17]){let rmax=0,smax=0,nodes=0,sur=0;for(const A of negativeBand(u))for(const B of negativeBand(6,0)){const x=componentSystem(A,B);rmax=Math.max(rmax,x.maxBound);smax=Math.max(smax,x.shiftBound);nodes+=x.nodes;sur+=x.remaining;}minor.push({u,s:6,rmax,smax,nodes,sur});}
assert.deepEqual(minor,[{"u":16,"s":6,"rmax":16,"smax":22,"nodes":86976,"sur":0},{"u":17,"s":6,"rmax":16,"smax":16,"nodes":51168,"sur":0}]);
const csv=fs.readFileSync('../enumeration/signed-sphere-polynomials-2-1024.csv','utf8').trim().split('\n').slice(1).map(s=>s.split(',').map(Number));
const left=[];for(const [n,...g]of csv){if(n<5||n>=830)continue;let u=0;
 for(let d=g.length-1;d>0;d--){u+=g[d];if(u>50)break;if(u>=32&&g[d-1]-g[d]<8)left.push([n,d,g[d-1],g[d],u]);}}
assert.deepEqual(left,[[5,6,20,20,44]]);const small=fullProfile(5,true);assert.equal(small[6],10);assert.equal(small[5],10);
console.log(JSON.stringify({actual,shifts,minor,remainingOriginalLevels:left,projectiveFive:small}));
