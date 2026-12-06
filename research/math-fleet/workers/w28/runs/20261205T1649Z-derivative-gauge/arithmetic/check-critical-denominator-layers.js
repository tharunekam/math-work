'use strict';

// Exhaustive finite regression for the layer identities, including even labels.
function gcd(a,b) {
  while(b!==0n) [a,b]=[b,a%b];
  return a;
}
function check() {
  const primes=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n];
  const phi=new Map([[1n,1n]]);
  for(const p of primes) {
    for(const [m,f] of [...phi.entries()]) phi.set(m*p,f*(p-1n));
  }
  let maxDepth=0, comparisons=0, evenLabels=0, evenCancellation=0;
  const depthHistogram={};
  for(const [m,f] of phi) {
    if(m%2n===0n) ++evenLabels;
    const g=gcd(m,f), c0=f/g;
    if(g%2n===0n) ++evenCancellation;
    let n=m, c=c0, d=m/g;
    const Js=[];
    let depth=0;
    while(n>1n || Js.length<5) {
      if(d>1n) ++depth;
      if(!phi.has(d) || n%d!==0n || gcd(n/d,d)!==1n || gcd(d,phi.get(d))!==1n ||
          phi.get(n)*d!==c*n) throw Error('layer invariant failed at '+m);
      const j=gcd(c,phi.get(d));
      Js.push(j);
      n/=d;
      c/=j;
      d=phi.get(d)/j;
      const independentlyReduced=gcd(n,phi.get(n));
      if(d!==n/independentlyReduced || c!==phi.get(n)/independentlyReduced)
        throw Error('next fraction disagreement at '+m);
      const s=Js.length;
      const W=Js.reduce((v,x,i)=>v*x**BigInt(s-i),1n);
      if(g*W<c0**BigInt(s)) throw Error('weighted inequality failed at '+m);
      ++comparisons;
    }
    maxDepth=Math.max(maxDepth,depth);
    depthHistogram[depth]=(depthHistogram[depth]||0)+1;
  }
  return {labels:phi.size,evenLabels,evenCancellation,comparisons,maxDepth,depthHistogram};
}
if(require.main===module) console.log(JSON.stringify(check(),null,2));
module.exports={check};
