#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs');
const {negativeBand,bandTable}=require('./upper_tail_inverse_contours.js');
const {fullProfile}=require('./effective_signed_tail.js');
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
function mixedOrbit(A){
 const X=A.map(a=>basis.map(k=>raw(k,a)));let spaces=[[]],largest=0,nodes=0,remaining=0,forced=0;
 for(const x of X){const opts=X.flatMap(y=>constraints(x.map(adj),y).concat(constraints(x.map(adj),y.map(D))));const next=new Map,done=new Map;
 for(const V of spaces)for(const O of opts){const H=hnf(V.concat(O)),k=H.map(String).join(';');nodes++;if(done.has(k)){largest=Math.max(largest,done.get(k));continue;}const n=bound(H);if(n){largest=Math.max(largest,n);done.set(k,n);}else next.set(k,H);}spaces=[...next.values()];}
 for(const H of spaces){const h=H.map(String).join(';');const ok=X.some(x=>X.some(y=>constraints(x,y.map(D)).some(Z=>hnf(H.concat(Z)).map(String).join(';')===h)));
 if(ok)forced++;else remaining++;}
 return {largest,nodes,forced,remaining};}
const projCanon=m=>m.find(x=>x!==0)<0?m.map(x=>-x):m,I=[1,0,0,1],S=[0,1,-1,0],T=[1,1,0,1],U=[1,-1,0,1],J=[1,0,0,-1],inv=m=>projCanon([m[3],-m[1],-m[2],m[0]]),mul=(a,b)=>projCanon([a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]]),reflect=m=>projCanon([m[0],-m[1],-m[2],m[3]]),key=A=>A.map(a=>a.join(',')).sort().join(';'),norm=A=>{let k='~',best=[];for(const a of A){const B=A.map(b=>mul(inv(a),b)),s=key(B);if(s<k){best=B;k=s;}}return best;},nbr=m=>[mul(m,S),mul(m,T),mul(m,U)];

function ordinaryBand(maxF=13,deficitLimit=-1){
 const {D}=bandTable(maxF,false),canon=m=>m.find(x=>x!==0)<0?m.map(x=>-x):m;
 const I=[1,0,0,1],S=[0,1,-1,0],T=e=>[1,e,0,1];
 const mul=(a,b)=>canon([a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]]);
 const rho=m=>mul(S,canon([m[0],-m[1],-m[2],m[3]]));
 const flag=(a,b)=>a===2&&b!==1?4:a,enc=(a,b,u,v)=>((a*4+b)*5+u)*5+v;
 const W=a=>a===1?1:a===2?-1:0;
 function ok(a,b,u,v){const n=[b,u===4?2:u,v===4?2:v];if(a===0)return !n.includes(2)&&!n.includes(3);if(a===1)return n.includes(0)&&n.includes(2)&&!n.includes(3)&&!(u===4&&v===4);if(a===2)return n.includes(1)&&!n.includes(0);return n.every(x=>x>=2);}
 const key=A=>A.map(m=>m.join(',')).sort().join(';'),memo=new Map;
 function roots(eps){const C=mul(S,T(eps)),E=mul(mul(C,S),T(eps));return[C,E];}
 function rec(z,k,budget,eps){const mk=[z,k,budget,eps].join('/');if(memo.has(mk))return memo.get(mk);
  const pair=Math.floor(z/25),a=Math.floor(pair/4),b=pair%4,u=Math.floor(z/5)%5,v=z%5,hh=(a>=2)+(b>=2),p=W(a)+W(b),o=new Map;
  if(budget<D[z][k])return [];if(k===0)return budget===D[z][k]?[[]]:[];if(a===0&&b===0)return [];const [C,E]=roots(eps);
  for(let c=0;c<4;c++)for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let f=0;f<4;f++){
   if(!ok(a,b,u,flag(f,e))||!ok(b,a,v,flag(c,d)))continue;
   const i=enc(c,d,flag(b,a),flag(e,f)),j=enc(e,f,flag(d,c),flag(a,b));
   for(let h=0;h<=k-hh;h++){const l=k-hh-h;for(let px=D[i][h];px<=budget-p-D[j][l];px++){
   for(const x of rec(i,h,px,-eps))for(const y of rec(j,l,budget-p-px,-eps)){const F=[...(a>=2?[I]:[]),...(b>=2?[S]:[]),...x.map(m=>mul(C,m)),...y.map(m=>mul(E,m))];o.set(key(F),F);}}}
  }const outs=[...o.values()];memo.set(mk,outs);return outs;
 }
 const total=new Map;
 // Mark any one high dart as identity. Both sides of its unique rotation pair are independent half-trees.
 for(let a=2;a<=3;a++)for(let b=0;b<4;b++)for(let u=0;u<5;u++)for(let v=0;v<5;v++){
 // Specify the neighbor flags provided by the opposite face; these must be reconstructed there, so split at the central rotation pair directly.
 for(let c=0;c<4;c++)for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let f=0;f<4;f++){
 if (!ok(a,b,u,flag(f,e))||!ok(b,a,v,flag(c,d)))continue;
 const hi=(a>=2)+(b>=2),p=W(a)+W(b),i=enc(c,d,flag(b,a),flag(e,f)),j=enc(e,f,flag(d,c),flag(a,b));
 for(let c2=0;c2<4;c2++)for(let d2=0;d2<4;d2++)for(let e2=0;e2<4;e2++)for(let f2=0;f2<4;f2++){
 if(flag(f2,e2)!==u||flag(c2,d2)!==v)continue;
 const i2=enc(c2,d2,flag(b,a),flag(e2,f2)),j2=enc(e2,f2,flag(d2,c2),flag(a,b));
 const span=[i,j,i2,j2],orient=[-1,-1,1,1],bas=[...roots(1),...roots(-1)];
 function walk(t,k,diff,seq){
 if(t===4){if(k===0&&diff<=deficitLimit){const A=[I,...(b>=2?[S]:[]),...seq.flat()];total.set(key(A),A);}return;}
 for(let h=0;h<=k;h++){const cost=D[span[t]][h];if(cost>=10000)continue;
 // use lower bounds for every remaining budget, including possible negative residuals
 let lo=10000;
 function rest(v,K,z){if(v===span.length){if(K===0)lo=Math.min(lo,z);return;}for(let hh=0;hh<=K;hh++)if(D[span[v]][hh]<10000)rest(v+1,K-hh,z+D[span[v]][hh]);}
 rest(t+1,k-h,0);
 for(let charge=cost;charge<=deficitLimit-diff-lo;charge++)
 for(const X of rec(span[t],h,charge,orient[t]))walk(t+1,k-h,diff+charge,[...seq,X.map(m=>mul(bas[t],m))]);}}
 walk(0,maxF-hi,p,[]);
 }
 }}return [...total.values()];}

function shifts(A){const M=Math.max(...A.flatMap(x=>x.map(abs))),p=D(A[0]);let b=0;
 for(const a of A){const k=canon(raw(a,adj(p)));for(const z of A)b=Math.max(b,...raw(k,D(z)).map(t=>abs(t)+M));}return b;}
const whole=[];for(const u of [24,25,26]){const A=negativeBand(u);let b=0,sh=0,sur=0,nodes=0;for(const F of A){const o=signedSystems(F);b=Math.max(b,o.maxBound);sh=Math.max(sh,shifts(F));sur+=o.survivors;nodes+=o.nodes;}whole.push({u,count:A.length,b,sh,sur,nodes});}
assert.deepEqual(whole,[{"u":24,"count":2302,"b":25,"sh":272,"sur":0,"nodes":1031324},{"u":25,"count":674,"b":36,"sh":234,"sur":0,"nodes":308448},{"u":26,"count":9362,"b":36,"sh":503,"sur":0,"nodes":4598576}]);
const pairs=[];for(const [u,v,cu,cv] of [[16,8,-1,0],[17,8,-1,0],[18,6,-1,0],[19,6,-1,0],[20,6,-1,0],[18,8,-1,0],[16,10,-1,0],[24,2,-3,2],[24,1,-3,2]]){
 const A=negativeBand(u,cu),B=negativeBand(v,cv);let max=0,sh=0,sur=0,nodes=0;for(const a of A)for(const b of B){const x=componentSystem(a,b);max=Math.max(max,x.maxBound);sh=Math.max(sh,x.shiftBound);sur+=x.remaining;nodes+=x.nodes;}pairs.push({u,v,na:A.length,nb:B.length,max,sh,sur,nodes});}
assert.deepEqual(pairs,[{"u":16,"v":8,"na":8,"nb":2,"max":16,"sh":22,"sur":0,"nodes":48384},{"u":17,"v":8,"na":4,"nb":2,"max":16,"sh":16,"sur":0,"nodes":24928},{"u":18,"v":6,"na":32,"nb":2,"max":40,"sh":46,"sur":0,"nodes":494208},{"u":19,"v":6,"na":10,"nb":2,"max":40,"sh":36,"sur":0,"nodes":162720},{"u":20,"v":6,"na":126,"nb":2,"max":64,"sh":87,"sur":0,"nodes":2307840},{"u":18,"v":8,"na":32,"nb":2,"max":40,"sh":46,"sur":0,"nodes":262464},{"u":16,"v":10,"na":8,"nb":9,"max":36,"sh":22,"sur":0,"nodes":348800},{"u":24,"v":2,"na":8,"nb":3,"max":100,"sh":39,"sur":0,"nodes":56704},{"u":24,"v":1,"na":8,"nb":2,"max":100,"sh":39,"sur":0,"nodes":21504}]);
const cls=new Map;for(const F of ordinaryBand(13)){const B=norm(F);cls.set(key(B),B);}const exchanged=[...cls.values()].map(mixedOrbit);
assert.deepEqual(exchanged,[{"largest":10,"nodes":7540,"forced":2,"remaining":0},{"largest":7,"nodes":9932,"forced":2,"remaining":0},{"largest":9,"nodes":7228,"forced":0,"remaining":0},{"largest":9,"nodes":8580,"forced":2,"remaining":0},{"largest":9,"nodes":9932,"forced":0,"remaining":0},{"largest":8,"nodes":7852,"forced":2,"remaining":0},{"largest":9,"nodes":7436,"forced":2,"remaining":0},{"largest":8,"nodes":10036,"forced":2,"remaining":0}]);
const csv=fs.readFileSync('../enumeration/signed-sphere-polynomials-2-1024.csv','utf8').trim().split('\n').slice(1).map(x=>x.split(',').map(Number)),unresolved=[];
for(const [n,...g] of csv){if(n<5||n>=504)continue;let u=0;for(let d=g.length-1;d>0;d--){u+=g[d];if(u>56)break;if(u>=48&&g[d-1]-g[d]<8)unresolved.push([n,d,g[d-1],g[d],u]);}}
assert.deepEqual(unresolved,[[6,6,31,30,52]]);const q6=fullProfile(6,true);assert.equal(q6[5],15);assert.equal(q6[6],15);
console.log(JSON.stringify({whole,pairs,exchanged,unresolved,projectiveSix:q6}));
