'use strict';
function prime(p){for(let d=2;d*d<=p;d++)if(p%d===0)return false;return p>=2;}
function powm(a,e,n){let z=1n;for(;e;e/=2n){if(e%2n)z=z*a%n;a=a*a%n;}return z;}
function divisors(n){
 let t=n;const f=[];for(let p=2;p*p<=t;p+=p===2?1:2){if(t%p)continue;let e=0;while(t%p===0){t/=p;e++;}f.push([p,e]);}if(t>1)f.push([t,1]);
 let ds=[1];for(const [p,e] of f){const old=ds.slice();let m=1;for(let i=1;i<=e;i++){m*=p;for(const d of old)ds.push(d*m);}}return ds;
}
function verify(){
 let bases=0,cubePairs=0,divisorChecks=0,noncubeComposites=0,modularEquivalences=0,orbitTerms=0,primePowerTerms=0;
 for(let p=2;p<=512;p++)if(prime(p))for(let a=1,k=p;k<=512;k*=p,a++){
  bases++;const n=k**4+1,ds=divisors(n),hit=ds.filter(d=>d>1&&d<n&&(d-1)%k===0).sort((x,y)=>x-y);
  divisorChecks+=ds.length-2;
  if(a%3===0){
   const g=p**(a/3),t=g**4,expected=[1+t,1-t+t*t];
   if(JSON.stringify(hit)!==JSON.stringify(expected))throw Error('cube factors '+k);cubePairs++;
  }else{
   if(hit.length)throw Error('noncube factor '+k);
   if(ds.length>2){
    noncubeComposites++;
    for(let b=2n;b<=30n;b++){const N=BigInt(n);if((powm(b,N-1n,N)===1n)!==(powm(b,BigInt(k/p),N)===1n))throw Error('modular order '+k);modularEquivalences++;}
   }
  }
 }
 for(let g=2n;g<=120n;g++){
  let old=0n,u=1n;
  for(let n=1;n<=180&&u*g<=10n**100n;n++){if(n>=2){
   orbitTerms++;
   for(let p=2;p<=Number(g);p++)if(prime(p)&&g%BigInt(p)===0n){let k=g*u;while(k%BigInt(p)===0n)k/=BigInt(p);if(k===1n){primePowerTerms++;if(n!==2)throw Error('prime-power Lucas term');}}
  }[old,u]=[u,g*g*u-old];}
 }
 return {primePowerBasesThrough512:bases,verifiedProperDivisors:divisorChecks,cubePairs,noncubeComposites,modularEquivalences,distinctLucasOrbitTerms:orbitTerms,observedPrimePowerOrbitTerms:primePowerTerms};
}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify(),null,2));
