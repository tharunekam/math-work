'use strict';
function power(base,e,m){let r=1n;for(base%=m;e;e/=2n,base=base*base%m)if(e%2n)r=r*base%m;return r;}
function primes(n){const bad=new Uint8Array(n+1),ps=[];for(let p=2;p<=n;p++)if(!bad[p]){ps.push(p);for(let m=p*p;m<=n;m+=p)bad[m]=1;}return ps;}
function factor(n){const f=[];for(let p=2;p*p<=n;p++)if(n%p===0){let v=0;while(n%p===0){n/=p;v++;}f.push([p,v]);}if(n>1)f.push([n,1]);return f;}
function phi(n){let r=n;for(const [p] of factor(n))r=r/p*(p-1);return r;}
function oneCase(b,e,K,P){
 const ps=primes(P),rows=[],last=new Int32Array(K+1),failing=new Uint8Array(K+1);
 let classified=0,pairEquivalences=0,exactRootCounts=0;
 for(const p of ps){
  const roots=[];for(let t=0;t<p;t++)if(power(BigInt(t),BigInt(e),BigInt(p))===BigInt(p-1))roots.push(t);
  if(2*e%p!==0){let v=e;while(v%2===0)v/=2;let count=0;for(let w=1;w<=v;w++)if(v%w===0){const ord=2*e/v*w;if((p-1)%ord===0)count+=phi(ord);}
   if(count!==roots.length)throw Error('cyclotomic root count');exactRootCounts++;
  }
  let d=null,R=null;
  if(b%p!==0){d=p-1;for(const [q] of factor(d))while(d%q===0&&power(BigInt(b),BigInt(d/q),BigInt(p))===1n)d/=q;
   R=1;for(const [u,h]of factor(d))R*=u**Math.ceil(h/e);
   if((p-1)%R||R>=p||power(BigInt(b),BigInt(d),BigInt(p))!==1n)throw Error('order/root constraint');}
  let both=0;
  for(const t of roots)for(let k=t||p;k<=K;k+=p){
   last[k]=p;
   const ke=BigInt(k)**BigInt(e),ok=power(BigInt(b),ke,BigInt(p))===1n,allowed=d!==null&&k%R===0;
   if(ok!==allowed)throw Error('order root equivalence');
   if(allowed)both++;else failing[k]=1;
   pairEquivalences++;
  }
  rows.push({p,roots:roots.length,order:d,requiredDivisor:R,compatibleIncidences:both});
 }
 let passes=0,noSmallFactor=0,largestSmallFactor=0,filtered=0;
 for(let k=1;k<=K;k++){
  if(failing[k])filtered++;
  const x=BigInt(k)**BigInt(e);if(power(BigInt(b),x,x+1n)!==1n)continue;
  passes++;if(failing[k])throw Error('sieve excluded actual pass');
  if(last[k]===0)noSmallFactor++;else largestSmallFactor++;classified++;
 }
 if(classified!==passes)throw Error('non-disjoint cases');
 return {base:b,exponent:e,maxK:K,sievePrimeCeiling:P,primes:rows.length,exactCyclotomicRootCounts:exactRootCounts,primeRootIncidencesReplayed:pairEquivalences,
  inputsExcludedByLocalOrders:filtered,actualPassingInputs:passes,passingWithoutSmallPrime:noSmallFactor,passingWithDesignatedPrime:largestSmallFactor};
}
function run(){return {cases:[[3,4,30000,503],[2,6,10000,401],[5,12,5000,317],[7,3,10000,383],[3,8,10000,397]].map(x=>oneCase(...x)),rootLeanVerdict:null};}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run(),null,2));
