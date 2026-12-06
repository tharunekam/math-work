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
 const primes=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n,59n,61n,67n,71n,73n,79n,83n,89n,97n];
 let seed=1729,labels=0,pairChecks=0,sideChecks=0;
 function next(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
 for(let trial=0;trial<14000;trial++) {
  const mask=next()%(2**primes.length-1)+1;
  let m=1n,pm=1n;
  for(let i=0;i<primes.length;i++) if((mask>>i)&1){m*=primes[i];pm*=primes[i]-1n;}
  const common=gcd(m,pm),c=pm/common,d=m/common,q=primes.findLast(x=>d%x===0n),t=d/q;
  const ht=gcd(c,q-1n),v=(q-1n)/ht,phit=primes.reduce((z,p)=>t%p===0n?z*(p-1n):z,1n);
  const j=gcd(c/ht,phit),D=phit/j,c1=c/(ht*j),phiv=phi(v),G=gcd(c1,phiv);
  const U=phiv/G,V=c1/G,F=D*U,N=t*v;
  for(const [a,b] of [[3n,4n],[5n,7n],[7n,11n],[11n,17n]]) {
   const k=b*c-a*d,Y=(a*t+k)/ht;
   if(!Y||!k)continue;
   for (const z of divisors(v)) {
    const E=t*z, pe=phit*phi(z);
    if(gcd(E,Y)>b*b || (F*(a*N+Y))%pe!==0n)throw Error('side divisor');
    sideChecks++;
   }
   const factors=primes.filter(p=>v%p===0n);
   for(let i=0;i<factors.length;i++)for(let j0=i+1;j0<factors.length;j0++) {
    const p=factors[i],r=factors[j0],u=v/(p*r),L=b*V*phit*phi(u),A=a*F*t*u,Q=L-A;
    if((Q*p-L)*(Q*r-L)!==L*L-Q*(L-F*Y))throw Error('bilinear');
    if((L<A?L:A)>F*(Y<0n?-Y:Y) && (Q===0n || L*L-Q*(L-F*Y)===0n))throw Error('degeneracy');
    pairChecks++;
   }
  }
  labels++;
 }
 if(!pairChecks||!sideChecks)throw Error('empty calibration');
 return {labels,pairChecks,sideChecks,scope:'Exact arithmetic, including nondegeneracy when its size hypothesis holds'};
}
if(require.main===module)console.log(JSON.stringify(run(),null,2));
