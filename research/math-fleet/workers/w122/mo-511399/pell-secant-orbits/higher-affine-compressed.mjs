import { sqrt, primes, factors, gcd, modBig, invBig, normInputs, fundamental, orbitSeeds, quadraticProduct, quadraticPower } from './higher-affine-parameter-kernel.mjs';
import {readFileSync} from 'node:fs';
const summary=JSON.parse(readFileSync(new URL('./higher-affine-all-result.json',import.meta.url),'utf8'));
function compressedRows(summary){
 const rows=[];for(const z of summary.good){const u=BigInt(z.u),v=BigInt(z.v),m=BigInt(z.m),K=m*u*v*(u+v),D=BigInt(z.D),eps=z.epsilon.map(BigInt),max=K*10n**200n-v,cap=max+1n,clip=x=>x>cap?cap:x;
  function mul(a,b){return [clip(a[0]*b[0]+D*a[1]*b[1]),clip(a[0]*b[1]+a[1]*b[0])];}
  for(const g of z.groups){const seed=g.seed.map(BigInt);for(let t=0n;t<4n;t++){
   const j=BigInt(g.first)+t*BigInt(g.period);let X=[1n,0n],Q=eps;
   for(let e=j;e;e>>=1n){if(e%2n)X=mul(X,Q);Q=mul(Q,Q);}const zz=mul(seed,X)[0];if(zz<=max)continue;
   rows.push({u:z.u,v:z.v,m:z.m,D,eps,seed,j});}}
 }return rows;}
function modCoefficients(row,mod){
 const u=BigInt(row.u),v=BigInt(row.v),m=BigInt(row.m),q=BigInt(mod),K=m*u*v*(u+v),big=K*(u+v)*q,pt=quadraticProduct(row.seed,quadraticPower(row.eps,row.j,row.D,big),row.D,big);
 if((pt[0]+v)%K)throw Error('compressed b');const b=(pt[0]+v)/K,t=(u-v)*b-2n/(m*v);if(t%(u+v))throw Error('compressed a');const a=t/(u+v),R=m*u*u;
 return [a,b,a+b+a*b*R].map(z=>Number((z%q+q)%q));}
function compressedScan(summary,cap){
 const source=compressedRows(summary),ps=primes(2000).filter(p=>p>=5),allowed=new Map;
 for(const p of ps){const s=new Uint8Array(p);for(let i=0;i<p;i++)s[i*i%p]=1;allowed.set(p,s);}
 let total=0,extra=[],controls=0,used=0,maxUsed=0;
 for(const row of source){const {u,v,m}=row,t=new Set([m*v*v,m*v*(u+v)/2,m*u*u].filter(x=>x<=cap)),size=Math.floor(cap/32)+1,words=new Uint32Array(size).fill(0xffffffff),live=Uint32Array.from({length:size},(_,i)=>i);let n=size;
  const pool=ps.slice(0,27).map(p=>{const [a,b,c]=modCoefficients(row,p),s=allowed.get(p),ok=Uint8Array.from({length:p},(_,i)=>s[((1+a*i)*(1+b*i)%p)*(1+c*i)%p]),count=ok.reduce((a,b)=>a+b);const masks=new Uint32Array(p);let w=0;for(let j=0;j<32;j++)w|=ok[j%p]<<j;for(let j=0;j<p;j++){masks[j]=w;w=w>>>1|ok[(j+32)%p]<<31;}return {p,count,masks};}).sort((a,b)=>a.count*b.p-b.count*a.p);
  for(const z of pool){let w=0;for(let j=0;j<n;j++){let i=live[j],b=words[i]&z.masks[32*i%z.p];if(b){words[i]=b;live[w++]=i;}}n=w;}
  let xs=[];for(let j=0;j<n;j++){const i=live[j];let bits=words[i];while(bits){const x=32*i+31-Math.clz32(bits&-bits);bits&=bits-1;if(x>0&&x<=cap)xs.push(x);}}
  for(const x of t)if(!xs.includes(x))throw Error('lost known compressed input');controls+=t.size;xs=xs.filter(x=>!t.has(x));
  let i=27;while(xs.length&&i<ps.length){const p=ps[i++],[a,b,c]=modCoefficients(row,p),s=allowed.get(p);xs=xs.filter(x=>{x%=p;return s[((1+a*x)*(1+b*x)%p)*(1+c*x)%p];});}
  maxUsed=Math.max(maxUsed,i);used+=i;if(xs.length)extra.push({u,v,m,seed:row.seed.map(String),j:String(row.j),xs});total++;
 }return {cap,models:total,cases:cap*total,controlInputs:controls,primeApplications:used,maxUsed,extra};}
console.log(JSON.stringify(compressedScan(summary,1048576)));
