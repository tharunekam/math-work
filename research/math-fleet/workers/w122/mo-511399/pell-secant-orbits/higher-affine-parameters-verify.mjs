import { sqrt, primes, factors, gcd, modBig, invBig, normInputs, fundamental, orbitSeeds, quadraticProduct, quadraticPower } from './higher-affine-parameter-kernel.mjs';
import {readFileSync} from 'node:fs';
const summary=JSON.parse(readFileSync(new URL('./higher-affine-all-result.json',import.meta.url),'utf8'));
function bruteRoots(D,h){
 if(h===1)return [0n];const n=Number(D),h2=h*h,roots=[];for(let r=0;r<h;r++){if((r*r-n)%h)continue;for(let k=r;k<h2;k+=h)if((k*k-n)%h2===0)roots.push(BigInt(k));}
 return roots;}
function trialFactors(x){const f=[];for(let p=2;p*p<=x;p++)if(x%p===0){let e=0;while(x%p===0){x/=p;e++;}f.push([p,e]);}if(x>1)f.push([x,1]);return f;}
function matMul(x,y,m){return [(x[0]*y[0]+x[1]*y[2])%m,(x[0]*y[1]+x[1]*y[3])%m,(x[2]*y[0]+x[3]*y[2])%m,(x[2]*y[1]+x[3]*y[3])%m];}
function matPow(x,k,m){let r=[1n,0n,0n,1n];for(const bit of k.toString(2)){r=matMul(r,r,m);if(bit==='1')r=matMul(r,x,m);}return r;}
function onVector(T,z,m){return [(T[0]*z[0]+T[1]*z[1])%m,(T[2]*z[0]+T[3]*z[1])%m];}
function checkLocal(seed,eps,D,Zmod,Zres,Ymod,powers){
 const constraints=[];
 for(const [p,ex,ey]of powers){let L=1n,old=[0n],mod=1n;const P=BigInt(p);
  for(let i=1;i<=Math.max(ex,ey);i++){mod*=P;const A=[eps[0]%mod,(D*eps[1])%mod,eps[1]%mod,eps[0]%mod],f=i===1?[...new Set([p,...trialFactors(p-1).map(v=>v[0]),...trialFactors(p+1).map(v=>v[0])])]:[p];
   let jump=i===1?BigInt(p)*(BigInt(p)**2n-1n):L*P;for(const q of f){const Q=BigInt(q);while(jump%Q===0n){const z=matPow(A,jump/Q,mod);if(z[0]!==1n||z[1]||z[2]||z[3]!==1n)break;jump/=Q;}}if(jump%L)throw Error('order extension');
   const ret=matPow(A,jump,mod);if(ret[0]!==1n||ret[1]||ret[2]||ret[3]!==1n)throw Error('matrix order');const step=matPow(A,L,mod),newList=[],mz=P**BigInt(Math.min(i,ex)),my=P**BigInt(Math.min(i,ey)),target=BigInt(Zres)%mz;
   for(const residue of old){let z=onVector(matPow(A,residue,mod),seed,mod);for(let a=residue;a<jump;a+=L){if(z[0]%mz===target&&z[1]%my===0n)newList.push(a);z=onVector(step,z,mod);}}
   old=newList;L=jump;if(!old.length)return null;
  }constraints.push([L,old]);
 }
 constraints.sort((a,b)=>a[1].length-b[1].length);
 let leaves=0,first=null,finalL=1n;function visit(i,x,M){
  if(i===constraints.length){leaves++;if(first===null||x<first)first=x;finalL=M;return;}
  const [L,candidates]=constraints[i],g=gcd(M,L),h=L/g,iv=h===1n?0n:invBig(M/g%h,h);for(const z of candidates){if((z-x)%g)continue;const t=h===1n?0n:modBig((z-x)/g*iv,h);visit(i+1,x+M*t,M*h);}}
 visit(0,0n,1n);return leaves?{count:leaves,first:String(first),period:String(finalL)}:null;}
function verifyAll(summary,upper){
 let pencils=0,split=0,nonempty=0,testedSeeds=0,solvableSeeds=0,classes=0,maxSeeds=0;
 const lookup=new Map(summary.good.map(r=>[[r.u,r.v,r.m].join(','),r]));
 for(let u=2;u<=upper;u++)for(let v=1;v<=2;v++)for(let m=1;m*v<=2;m++){
  if(u<=v||gcd(v,u)!==1||(m*v*(u+v))%2)continue;const gcd0=gcd(u-v,u+v);if((2/(m*v))%gcd0)continue;pencils++;const target=lookup.get([u,v,m].join(',')),rad=2*v*(u+v),K=m*u*v*(u+v),k=2*u+v;
  let d=1;for(let h=2;h*h<=rad;h++)if(rad%(h*h)===0)d=h;
  const D=BigInt(rad/(d*d));
  if(D===1n){split++;for(let a=1;a<=k;a++){if(k*k%a)continue;const b=k*k/a;if((a+b)%2||(b-a)%(2*d))continue;const z=(a+b)/2;if((z+v)%K)continue;const y=(z+v)/K,t=(u-v)*y-2/(m*v);if(t>0&&t%(u+v)===0)throw Error('split positive');}if(target)throw Error('split record');continue;}
  const eps=fundamental(D),seeds=orbitSeeds(k,D,eps,bruteRoots);testedSeeds+=seeds.length;maxSeeds=Math.max(maxSeeds,seeds.length);
  if(target&&(target.D!==String(D)||target.epsilon.join(',')!==eps.join(',')))throw Error('Pell field');
  const seen=new Map((target?.groups||[]).map(g=>[g.seed.join(','),g])),Zmod=K*(u+v)/gcd0;
  let b=0;while(((u-v)*b-2/(m*v))%(u+v))b++;
  const zres=(K*b-v+Zmod)%Zmod,po=new Map(trialFactors(Zmod).map(([p,e])=>[p,[e,0]]));
  for(const[p,e]of trialFactors(d)){if(!po.has(p))po.set(p,[0,0]);po.get(p)[1]=e;}
  const powers=[...po].map(([p,es])=>[p,...es]);let active=0;
  for(const seed of seeds){const x=checkLocal(seed,eps,D,Zmod,zres,d,powers),r=seen.get(seed.join(','));if(!!x!==!!r)throw Error('orbit classification');if(x){if(x.first!==r.first||x.period!==r.period||x.count!==r.count)throw Error('CRT data');solvableSeeds++;classes+=x.count;active++;seen.delete(seed.join(','));}}
  if(seen.size||!!target!==!!active)throw Error('pencil classification');if(active)nonempty++;
 }
 return {pencils,split,nonempty,testedSeeds,solvableSeeds,classes,maxSeeds};}
console.log(JSON.stringify(verifyAll(summary,1200)));
