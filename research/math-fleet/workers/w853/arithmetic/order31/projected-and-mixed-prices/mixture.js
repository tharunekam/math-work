"use strict";
module.exports = (function mixtureCore(){
function rat(x){if(typeof x==='number'&&!Number.isSafeInteger(x))throw Error('noninteger');return BigInt(x);}
function assignment(A){const n=A.length;if(!n)return {col:[],u:[],v:[],opt:0n};
 const u=Array(n+1).fill(0n),v=Array(n+1).fill(0n),p=Array(n+1).fill(0),way=Array(n+1).fill(0);
 for(let i=1;i<=n;i++){p[0]=i;let j0=0;const ds=Array(n+1).fill(null),used=Array(n+1).fill(false);
 do {used[j0]=true;const i0=p[j0];let delta=null,j1=0;for(let j=1;j<=n;j++)if(!used[j]){
 const x=A[i0-1][j-1]-u[i0]-v[j];if(ds[j]===null||x<ds[j]){ds[j]=x;way[j]=j0;}
 if(delta===null||ds[j]<delta){delta=ds[j];j1=j;}}
 if(delta===null)throw Error('empty augmentation');for(let j=0;j<=n;j++)if(used[j]){u[p[j]]+=delta;v[j]-=delta;}else if(ds[j]!==null)ds[j]-=delta;
 j0=j1;}while(p[j0]!==0);
 do {const j1=way[j0];p[j0]=p[j1];j0=j1;}while(j0!==0);}
 const col=Array(n);for(let j=1;j<=n;j++)col[p[j]-1]=j-1;const opt=col.reduce((s,j,i)=>s+A[i][j],0n);
 const U=u.slice(1),V=v.slice(1);for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(U[i]+V[j]>A[i][j])throw Error('nondual');
 if(opt!==[...U,...V].reduce((s,x)=>s+x,0n))throw Error('duality gap');return{col,u:U,v:V,opt};}
function bound(n,F,B,W,mu,Emax=175){const weights=W.map(rat),M=rat(mu);if(weights.length!==B.length||weights.some(w=>w<0n)||!weights.some(w=>w>0n)||M<0n)throw Error('weights');
const ids=Array.from({length:n-1},(_,i)=>i+1),ds=new Set(),ks=new Set();let energy=0;
for(const [d,k]of F){if(!ids.includes(d)||!ids.includes(k)||ds.has(d)||ks.has(k))throw Error('fixed');ds.add(d);ks.add(k);energy+=(d-k)**2;}
const R=ids.filter(d=>!ds.has(d)),K=ids.filter(k=>!ks.has(k));
const edge=(d,k)=>B.reduce((s,b,i)=>s+weights[i]*rat(b.cost[d][k]),0n);
let base=B.reduce((s,b,i)=>s+weights[i]*rat(b.base),0n)+M*BigInt(energy-Emax);for(const[d,k]of F)base+=edge(d,k);
const a=assignment(R.map(d=>K.map(k=>edge(d,k)+M*BigInt((d-k)**2))));
return {base:String(base),minimum:String(base+a.opt),weight:String(weights.reduce((s,w)=>s+w,0n)),u:a.u.map(String),v:a.v.map(String),permutation:R.map((d,i)=>[d,K[a.col[i]]])};}
return{assignment,bound};})();
