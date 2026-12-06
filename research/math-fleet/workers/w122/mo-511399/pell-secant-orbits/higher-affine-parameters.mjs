import { sqrt, primes, factors, gcd, modBig, invBig, normInputs, fundamental, orbitSeeds, quadraticProduct, quadraticPower } from './higher-affine-parameter-kernel.mjs';
function constraints(seed,epsilon,D,paramMod,z0,divY){
 const facts=new Map;for(const [p,e]of factors(paramMod))facts.set(p,[e,0]);for(const[p,e]of factors(divY)){if(!facts.has(p))facts.set(p,[0,e]);else facts.get(p)[1]=e;}
 let joint=[0n],jointOrder=1n;
 for(const [p,[fZ,fY]]of facts){let local=[0n],L=1n,m=1n;const P=BigInt(p);
  for(let e=1;e<=Math.max(fZ,fY);e++){m*=P;const d=quadraticPower(epsilon,L,D,m);let kk=1n,w=d;while(w[0]!==1n||w[1]!==0n){w=quadraticProduct(w,d,D,m);kk++;if(kk>BigInt(2*p+4))throw Error('local period');}
   const zmod=P**BigInt(Math.min(fZ,e)),ymod=P**BigInt(Math.min(fY,e)),a=BigInt(z0)%zmod,res=[];
   for(const b of local){let base=quadraticProduct(seed,quadraticPower(epsilon,b,D,m),D,m);for(let j=0n;j<kk;j++){if(base[0]%zmod===a&&base[1]%ymod===0n)res.push(b+j*L);base=quadraticProduct(base,d,D,m);}}
   L*=kk;local=res;if(!local.length)return null;
  }
  const g=gcd(jointOrder,L),t=L/g,newOrder=jointOrder*t,next=[];for(const a of joint)for(const b of local){if((b-a)%g)continue;const j=t===1n?0n:modBig((b-a)/g*invBig(jointOrder/g%t,t),t);next.push(a+jointOrder*j);}jointOrder=newOrder;joint=next;if(!joint.length)return null;
 }joint.sort((a,b)=>a<b?-1:1);return {period:jointOrder,indices:joint};}
function infiniteCensus(uMax){
 let pencils=0,split=0,splitModels=0,orbits=0,admissibleOrbits=0,good=[],none=0,maxSeeds=0;
 for(let u=2;u<=uMax;u++)for(const [v,m]of [[1,1],[1,2],[2,1]]){if(u<=v||gcd(u,v)!==1||m*v*(u+v)%2||(2/(m*v))%gcd(u-v,u+v))continue;pencils++;
  const d0=2*v*(u+v),D=factors(d0).reduce((s,[p,e])=>e%2?s*BigInt(p):s,1n),s=Number(sqrt(BigInt(d0)/D)),k=2*u+v;
  if(D===1n){split++;const rr=normInputs(u,v,m,40);splitModels+=rr.length;if(rr.length)good.push({u,v,m,split:true,examples:rr});continue;}
  const epsilon=fundamental(D),seeds=orbitSeeds(k,D,epsilon),K=m*u*v*(u+v),g=gcd(u-v,u+v),B=(u+v)/g,rhs=2/(m*v);
  let b0=0;while(((u-v)*b0-rhs)%(u+v))b0++;const z0=(K*b0-v+K*B)%(K*B),details=[];orbits+=seeds.length;maxSeeds=Math.max(maxSeeds,seeds.length);
  for(const seed of seeds){const z=constraints(seed,epsilon,D,K*B,z0,s);if(!z)continue;admissibleOrbits++;details.push({seed:seed.map(String),period:String(z.period),indices:z.indices.map(String)});}
  if(!details.length){none++;continue;}good.push({u,v,m,D:String(D),epsilon:epsilon.map(String),details});
 }
 return {uMax,pencils,split,splitModels,orbits,admissibleOrbits,maxSeeds,none,good};}
const summarize=r=>{let counts={uMax:r.uMax,pencils:r.pencils,split:r.split,splitModels:r.splitModels,orbits:r.orbits,admissibleOrbits:r.admissibleOrbits,none:r.none,nonempty:r.good.length,good:r.good.map(z=>({u:z.u,v:z.v,m:z.m,D:z.D,epsilon:z.epsilon,groups:z.details?.map(s=>({seed:s.seed,period:s.period,count:s.indices.length,first:s.indices[0]}))}))};return counts;};
console.log(JSON.stringify(summarize(infiniteCensus(1200))));
