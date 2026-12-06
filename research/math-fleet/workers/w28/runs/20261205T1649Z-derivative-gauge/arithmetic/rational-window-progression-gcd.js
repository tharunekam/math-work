"use strict";
function run() {
  const gcd=(a,b)=>{while(b){const r=a%b;a=b;b=r;}return a<0?-a:a;};
  function phi(n){let v=n,m=n;for(let p=2;p*p<=m;p++)if(m%p===0){v-=v/p;while(m%p===0)m/=p;}return m>1?v-v/m:v;}
  const primes=[];for(let q=2;q<=97;q++)if(phi(q)===q-1)primes.push(q);
  let handCounts=0, congruences=0, residualChecks=0, successful=0;
  for(let t=1;t<=20;t++)for(let k=-t;k<=t;k++){
    if(!k||3%gcd(t,k)!==0)continue;
    const A=2*t,y=A+k;
    for(let n=1;n<=510;n++){
      const G=gcd(A*n+y,phi(n)), U=phi(n)/G;
      for(let h=1;h<=Math.min(n,Math.abs(y));h++){
        if(y%h||n%h)continue;
        for(let e=1;e<=Math.min(25,n/h);e++)if(n%(h*e)===0){
          const m=phi(h*e),g=gcd(m,U);
          if((U*(A*n+y))%m!==0||gcd(A*h*e,m/g)>gcd(A*h*e,y)||gcd(A*h*e,y)>6*h*gcd(e,y))throw Error("congruence");
          congruences++;
        }
        for(const p of primes)if((n/h)%p===0){
          const u=n/(h*p);
          if(U*(A*h*u+y)%(p-1)!==0)throw Error("large-prime divisor identity");
          residualChecks++;
        }
        handCounts++;
      }
      if(n%31===0)successful++;
    }
  }
  return {hDivisorPairs:handCounts,middleDivisorCongruences:congruences,largePrimeIdentities:residualChecks,regularSamples:successful};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
