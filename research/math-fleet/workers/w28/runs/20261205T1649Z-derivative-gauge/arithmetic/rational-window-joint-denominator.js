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
  const primes=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n];
  let labels=0,centers=0,progressions=0,recovered=0;
  for (let mask=1;mask<2**primes.length;mask++) {
    let m=1n,phiM=1n;
    for (let i=0;i<primes.length;i++) if((mask>>i)&1) {
      m*=primes[i];phiM*=primes[i]-1n;
    }
    const common=gcd(m,phiM),d=m/common,c=phiM/common;
    const q=primes.findLast(p=>d%p===0n),t=d/q,h=gcd(c,q-1n),v=(q-1n)/h;
    const phit=primes.reduce((u,p)=>t%p===0n?u*(p-1n):u,1n);
    const j=gcd(c/h,phit),D=phit/j,c1=c/(h*j),pv=phi(v);
    const G=gcd(c1,pv),U=pv/G,V=c1/G,N=t*v;
    if(gcd(t,v)!==1n || (m/d)%(D*v)!==0n || gcd(d,D*v)!==1n)throw Error('peeling');
    const nPrimes=primes.filter(p=>N%p===0n);
    if(nPrimes.reduce((u,p)=>u*p,1n)!==N)throw Error('joint denominator not squarefree');
    const phiN=nPrimes.reduce((u,p)=>u*(p-1n),1n);
    for(const [a,b] of [[3n,4n],[5n,7n],[7n,11n],[11n,17n]]) {
      const k=b*c-a*d,y=a*t+k;
      if(!k||!y)continue;
      const Y=y/h;
      if(y%h || b*V*phiN!==D*U*(a*N+Y))throw Error('joint identity');
      if((a*t+k)/Y!==h || h*v+1n!==q || (a*d+k)/b!==c)throw Error('reconstruction');
      recovered++;
      // Every p-containing one-prime divisor tests the progression; prefix
      // products also exercise composite phi(e) without enumerating every divisor.
      let e=1n,pe=1n;
      for (const p of nPrimes) {
        e*=p;pe*=p-1n;
        for(const [z,pz] of [[p,p-1n],[e,pe]]) {
          const mod=pz/gcd(D*U,pz);
          if((D*U*(a*N+Y))%pz || Y%gcd(a*z,mod) || gcd(a*z,mod)>a*gcd(z,Y))
            throw Error('joint progression');
          progressions++;
        }
      }
      centers++;
    }
    labels++;
  }
  return {squarefreeLabels:labels,centerTests:centers,jointProgressionTests:progressions,
    reconstructedLabels:recovered,scope:'Exact identities and divisibility only'};
}
if(require.main===module)console.log(JSON.stringify(run(),null,2));
