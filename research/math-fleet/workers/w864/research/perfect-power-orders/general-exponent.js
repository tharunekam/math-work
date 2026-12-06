'use strict';
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function lcm(a,b){return a/gcd(a,b)*b;}
function factorSmall(k){let t=k,a=[];for(let p=2;p*p<=t;p++)if(t%p===0){let e=0;do{e++;t/=p;}while(t%p===0);a.push([p,e]);}if(t>1)a.push([t,1]);return a;}
function primeBound(k){
 if(!Number.isSafeInteger(k)||k<=0)throw Error('positive safe integer k required');
 const u=BigInt(k)**4n,N=u+1n;
 let exponent=1n;
 for(const [p,e] of factorSmall(k)){
   const ell=BigInt(p);let g=1n,max=1n;
   for(let j=1;j<=4*e;j++){
     g*=ell;const L=k%2===0?lcm(g,8n):g;
     const rem=(u/L)%L,s=rem||L;
     if((L+1n)**2n<=N&&L*L*(s-1n)+L*s<=u)max=g;
   }
   exponent*=max;
 }
 return exponent;
}
function powmod(a,e,N){let r=1n;for(a%=N;e;e>>=1n,a=a*a%N)if(e&1n)r=r*a%N;return r;}
function check(){
 const samples=[],maxK=600;let checkedFactors=0,composites=0,baseTests=0,cutCount=0,filters=0,primeRejections=0;
 for(let k=1;k<=maxK;k++){
  const u=BigInt(k)**4n,N=u+1n,E=primeBound(k),fac=factorSmall(Number(N));
  if(u%E)throw Error('reduced exponent not a divisor');
  const composite=fac.length>1||fac[0][1]>1;
  if(composite){composites++;for(const [p] of fac){
      if(E%gcd(u,BigInt(p-1)))throw Error('prime exponent missed');checkedFactors++;}
    for(let a=2n;a<=24n;a++){if((powmod(a,u,N)===1n)!==(powmod(a,E,N)===1n))throw Error('composite equivalence');baseTests++;}
  }
  if(E<u)cutCount++;
  let odd=k,two=1;while(odd%2===0){odd/=2;two*=2;}
  if(k%2===0&&k%3!==0&&two>=odd){filters++;if(!composite)primeRejections++;
    if((powmod(3n,E,N)===1n)!==(composite&&powmod(3n,u,N)===1n))throw Error('single-test equivalence');}
  if([6,10,14,20,24,32,40,56,70,72,128,160,224,315,360,512,560,600].includes(k))samples.push({k,full:String(u),reduced:String(E)});
 }
 return {through:maxK,composites,checkedDistinctPrimeFactors:checkedFactors,compositeBaseEquivalences:baseTests,shorterExponents:cutCount,
 oneTestRange:filters,oneTestPrimeRejections:primeRejections,samples,rootWitness:null};
}
module.exports={primeBound,check};
if(require.main===module)console.log(JSON.stringify(check(),null,2));
