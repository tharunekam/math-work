'use strict';
// Exact identities used before the dyadic summation. Run with Node.js.
function gcd(a,b) {
  if (a < 0n) a = -a;
  if (b < 0n) b = -b;
  while (b) [a,b] = [b,a%b];
  return a;
}
function divisors(n) {
  const found=[];
  for(let i=1n;i*i<=n;i++) if(n%i===0n) {
    found.push(i);
    if(i*i!==n) found.push(n/i);
  }
  return found;
}
function phi(n) {
  let out=n;
  for (let p=2n;p*p<=n;p++) if(n%p===0n) {
    out=out/p*(p-1n);
    while(n%p===0n)n/=p;
  }
  return n>1n ? out/n*(n-1n) : out;
}
function run() {
  let labels=0, centers=0, divisorChecks=0, largePrimeChecks=0, nontrivialJ=0;
  const primes=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n];
  for (let mask=1;mask<2**primes.length;mask++) {
    let den=1n,num=1n;
    for (let i=0;i<primes.length;i++) if ((mask>>i)&1) {
      den*=primes[i]; num*=primes[i]-1n;
    }
    const common=gcd(den,num),d=den/common,c=num/common;
    const q=primes.findLast(p=>d%p===0n),t=d/q,n=q-1n;
    const phit=primes.reduce((v,p)=>t%p===0n?v*(p-1n):v,1n);
    const h=gcd(c,n),v=n/h,j=gcd(c/h,phit),D=phit/j,c1=c/(h*j);
    const phiv=phi(v),G=gcd(c1,phiv),U=phiv/G;
    const scaled=D*v,phiScaled=primes.reduce((m,p)=>{
      if(scaled%p!==0n)return m;
      return m/p*(p-1n);
    },scaled);
    if(gcd(c1,phiScaled)>D*G)throw Error('second gcd');
    if(j>1n)nontrivialJ++;
    for(const [a,b] of [[3n,4n],[5n,7n],[7n,11n],[11n,17n]]) {
      const A=a*t,k=b*c-A*q,y=A+k;
      if(!k||!y)continue;
      if(y%h!==0n)throw Error('first gcd');
      const Y=y/h;
      if(A*v+Y!==b*j*c1 || gcd(A,Y)>a*b)throw Error('linear progression');
      for (const e of divisors(v)) {
        const M=b*j*phi(e),g=gcd(U,M),mod=M/g;
        if((U*(A*v+Y))%M || Y%gcd(A*e,mod) ||
            gcd(A*e,mod)>a*b*gcd(e,Y))throw Error('integral congruence');
        divisorChecks++;
      }
      for (const p of primes) if(v%p===0n) {
        if((U*(A*(v/p)+Y))%(p-1n)!==0n)throw Error('large prime congruence');
        largePrimeChecks++;
      }
      centers++;
    }
    labels++;
  }
  return {labels,centers,nontrivialJ,divisorChecks,largePrimeChecks,
    scope:'Exact cancellation and progression identities only'};
}
if(require.main===module)console.log(JSON.stringify(run(),null,2));
