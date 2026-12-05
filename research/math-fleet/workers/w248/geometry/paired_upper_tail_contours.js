#!/usr/bin/env node
'use strict';
const {bandTable,negativeBand}=require('./upper_tail_inverse_contours.js');
const {inverseCandidates}=require('./terminal_inverse_contours.js');
const {inversePartial,traceEmbed}=require('./terminal_partial_inverse_contours.js');
const canon=m=>m.find(x=>x!==0)<0?m.map(x=>-x):m,I=[1,0,0,1],S=[0,1,-1,0],T=[1,1,0,1],U=[1,-1,0,1],J=[1,0,0,-1],inv=m=>canon([m[3],-m[1],-m[2],m[0]]),det=m=>m[0]*m[3]-m[1]*m[2],mul=(a,b)=>canon([a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]]),rho=m=>canon([m[0],-m[1],-m[2],m[3]]),key=A=>A.map(a=>a.join(',')).sort().join(';'),norm=A=>{let k='~',best=[];for(const a of A){const B=A.map(b=>mul(inv(a),b)),s=key(B);if(s<k){best=B;k=s;}}return best;},nbr=m=>[mul(m,S),mul(m,T),mul(m,U)];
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
function pairedClosure(A) {
 const abs=Math.abs,gcd=(a,b)=>b?gcd(b,a%b):abs(a),sign=v=>Math.sign(v.find(x=>x!==0)||1),prim=v=>{if(v.some(x=>!Number.isSafeInteger(x)))throw Error('overflow');const d=v.reduce(gcd,0)*sign(v)||1;return v.map(x=>x/d);};
 const basis=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>+(i===j))),J=[1,0,0,-1];
 const m=(a,b)=>[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]],adj=a=>[a[3],-a[1],-a[2],a[0]],dot=(a,b)=>a.reduce((z,t,i)=>z+t*b[i],0);
 // All variables are the four coordinates of the same matrix g. Each disjunct means
 // adj(g a) = ± g b or adj(g a) = ± J g b J, including composite residue rings.
 const opts=A.map(a=>A.flatMap(b=>[0,1].flatMap(j=>[1,-1].map(e=>{
 const cols=basis.map(k=>{const l=adj(m(k,a)),r0=m(k,b),r=j?m(J,m(r0,J)):r0;return l.map((v,i)=>v-e*r[i]);});
 return basis.map((_,i)=>cols.map(c=>c[i]));}))));
 function intersect(B,rows){let V=B;for(const r of rows){const w=V.map(b=>dot(b,r)),p=w.findIndex(x=>x!==0);if(p===-1)continue;
 const nv=[];for(let i=0;i<V.length;i++)if(i!==p)nv.push(prim(V[i].map((x,j)=>x*w[p]-V[p][j]*w[i])));V=nv;if(!V.length)break;}return V;}
 // Each entry is a rational space of possible g; containment in a singular line also excludes all sufficiently large n.
 function ident(B){const R=B.map(v=>v.slice());let k=0;for(let col=0;col<4&&k<R.length;col++){
 const p=R.findIndex((v,i)=>i>=k&&v[col]);if(p<0)continue;[R[k],R[p]]=[R[p],R[k]];
 for(let i=0;i<R.length;i++)if(i!==k&&R[i][col])R[i]=prim(R[i].map((x,j)=>x*R[k][col]-R[k][j]*R[i][col]));k++;}
 return R.map(prim).map(String).join(';');}
 let spaces=[basis];let ns=[];for(const O of opts){const next=new Map;
 for(const B of spaces)for(const rows of O){const V=intersect(B,rows);if(!V.length||V.length===1&&det(V[0])===0)continue;next.set(ident(V),V);}
 spaces=[...next.values()];ns.push(spaces.length);if(!spaces.length)break;}
 return {spaces,ns};
}
function rootedRows(a,b,j,e,kind=0) {
 const basis=Array.from({length:4},(_,i)=>Array.from({length:4},(_,k)=>+(i===k))),J=[1,0,0,-1],m=(a,b)=>[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]],adj=a=>[a[3],-a[1],-a[2],a[0]],cols=basis.map(k=>{const t=m(k,a),l=kind===0?adj(t):t,r0=m(k,b),r=j?m(J,m(r0,J)):r0;return l.map((v,i)=>v-e*r[i]);});
 return basis.map((_,i)=>cols.map(c=>c[i]));}
function exactOverlap(A,v){
 const abs=Math.abs,gcd=(a,b)=>b?gcd(b,a%b):abs(a),dot=(r,b)=>r.reduce((z,x,i)=>z+x*b[i],0),k=v.findIndex(Boolean),inds=[0,1,2,3].filter(i=>i!==k);
 const fits=R=>R.every(r=>dot(r,v)===0),pr=r=>inds.map(i=>r[i]),D3=(a,b,c)=>a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0]);
 function index(R){let d=0;for(let i=0;i<R.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){d=gcd(d,D3(R[i],R[j],R[k]));if(d===1)return d;}return d;}
 const opt=A.map(a=>A.flatMap(b=>[0,1].flatMap(j=>[1,-1].map(e=>rootedRows(a,b,j,e)))).filter(fits));
 const coll=A.flatMap(a=>A.flatMap(b=>[1,-1].map(e=>rootedRows(a,b,1,e,1)))).filter(fits);
 let cases=0,good=0,out=[];const idx={};
 function rec(i,R){if(i===A.length){cases++;const rows=[...new Map(R.map(pr).map(r=>[r.join(),r])).values()],I=index(rows);
 if(!I)throw Error('not full rank');idx[I]=(idx[I]||0)+1;
 if(coll.some(Z=>index(rows.concat(Z.map(pr)))===I))good++;else out.push({rows:R,coll,v});return;}
 for(const v of opt[i])rec(i+1,R.concat(v));}
 rec(0,[]);return {cases,good,idx,opts:opt.map(l=>l.length),coll:coll.length,out};}
function componentPair(A,B){
 const basis=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>+(i===j))),J=[1,0,0,-1],abs=Math.abs,gcd=(a,b)=>b?gcd(b,a%b):abs(a),sign=v=>Math.sign(v.find(x=>x!==0)||1),prim=v=>{if(v.some(x=>!Number.isSafeInteger(x)))throw Error('overflow');const d=v.reduce(gcd,0)*sign(v)||1;return v.map(x=>x/d);};
 const m=(a,b)=>[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]],adj=a=>[a[3],-a[1],-a[2],a[0]],dot=(a,b)=>a.reduce((z,t,i)=>z+t*b[i],0);
 function intersect(B,rows){let V=B;for(const r of rows){const w=V.map(b=>dot(b,r)),p=w.findIndex(x=>x!==0);if(p===-1)continue;
 const nv=[];for(let i=0;i<V.length;i++)if(i!==p)nv.push(prim(V[i].map((x,j)=>x*w[p]-V[p][j]*w[i])));V=nv;if(!V.length)break;}return V;}
 // Each entry is a rational space of possible g; containment in a singular line also excludes all sufficiently large n.
 function ident(B){const R=B.map(v=>v.slice());let k=0;for(let col=0;col<4&&k<R.length;col++){
 const p=R.findIndex((v,i)=>i>=k&&v[col]);if(p<0)continue;[R[k],R[p]]=[R[p],R[k]];
 for(let i=0;i<R.length;i++)if(i!==k&&R[i][col])R[i]=prim(R[i].map((x,j)=>x*R[k][col]-R[k][j]*R[i][col]));k++;}
 return R.map(prim).map(String).join(';');}

 const opts=(X,Y,j)=>Y.flatMap(b=>[1,-1].map(e=>basis.map((_,i)=>basis.map((_,p)=>(j?m(J,m(X[p],J)):adj(X[p]))[i]-e*b[p][i]))));
 function shifts(A){const base=A[0],r=rho(base),help=new Set(A.map(String));return A.map(b=>mul(b,inv(r))).filter(u=>A.every(a=>help.has(String(mul(u,rho(a))))));}
 const gA=shifts(A),gB=shifts(B);const results=[];for(let ia=0;ia<A.length;ia++)for(let ib=0;ib<B.length;ib++){
 // Inverses intersect between components. Normalize the second translate:
 // h = adj(g a_anchor) adj(b_anchor) (the irrelevant overall sign is absorbed).
 const HA=basis.map(k=>m(adj(m(k,A[ia])),adj(B[ib]))),XA=A.map(a=>basis.map(k=>m(k,a))),XB=B.map(b=>HA.map(k=>m(k,b))),U=XA.concat(XB);let spaces=[basis];
 function filter(X,Y,j){const next=new Map,O=opts(X,Y,j);for(const V of spaces)for(const rows of O){const W=intersect(V,rows);if(!W.length||W.length===1&&det(W[0])===0)continue;next.set(ident(W),W);}spaces=[...next.values()];}
 filter(basis,gA.map(a=>basis.map(v=>m(v,a))),1);if(!spaces.length)continue;filter(HA,gB.map(a=>HA.map(v=>m(v,a))),1);
 for(const z of U){if(!spaces.length)break;filter(z,U,0);}
 if(spaces.length)results.push({ia,ib,spaces});
 }
 return results;
}
const sample=ordinaryBand(13);
if(sample.length!==104)throw Error('rooted ordinary count');
const classes=new Map;for(const X of sample){const F=norm(X);classes.set(key(F),F);}
if(classes.size!==8)throw Error('ordinary shape classes');
let nr=0,nAssign=0;for(const A of classes.values()){
 const passes=pairedClosure(A);
 for(const V of passes.spaces){if(V.length!==1)throw Error('unexpected non-line');
 const result=exactOverlap(A,V[0]);if(result.cases!==result.good)throw Error('possible disjoint reflected pair');
 nr++;nAssign+=result.cases;
 }}
console.log(JSON.stringify({rooted:sample.length,ordinary:classes.size,lines:nr,assignments:nAssign}));
const M=negativeBand(26);
if(M.some(X=>inverseCandidates(X).count.all))throw Error('26-point whole contour');
console.log(JSON.stringify({wholeAt26:M.length,compatible:0}));
for(const [a,b,limit,max] of [[20,6,-1,0],[18,8,-1,0],[24,2,-3,2]]){
 const major=negativeBand(a,limit),minor=negativeBand(b,max);let missed=0;
 for(const X of major){const z=inversePartial(X,a-b);if(z.unresolved>=a-b)throw Error('coverage');
 for(const J of z.missed){missed++;if(minor.some(Y=>traceEmbed(J.map(j=>X[j]),Y)))throw Error('partial match');}}
 console.log(JSON.stringify({a,b,major:major.length,minor:minor.length,missed,compatible:0}));}
const major=negativeBand(16),minor=negativeBand(10,0);let tested=0;
for(const X of major)for(const Y of minor){if(componentPair(X,Y).length)throw Error('two-piece reflected inverse');tested++;}
console.log(JSON.stringify({a:16,b:10,shapePairs:tested,anchorPairs:tested*160,compatible:0}));
