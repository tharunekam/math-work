// Independent finite replay of the start-prime upper bound and endpoint lower bound.
// Run with Node.js. Only ordinary integers smaller than 2^53 are used.
const maxX = 100_000_000;
const marked = new Uint8Array(Math.ceil(maxX/2));
for (let p=3;p*p<=maxX;p+=2)
  if (!marked[p>>1])
    for(let k=p*p;k<=maxX;k+=2*p) marked[k>>1]=1;
const primes=[2];
for(let n=3;n<=maxX;n+=2) if(!marked[n>>1]) primes.push(n);
function countPrimes(n) {
  let lo=0,hi=primes.length;
  while (lo<hi) { const mid=Math.floor((lo+hi)/2);
    if(primes[mid]<=n) lo=mid+1; else hi=mid;
  }
  return lo;
}
function counts(x) {
  let lo=1, sum=0, actual=0, lower=0;
  const max=(x===0?0:x-1), np=countPrimes(max);
  for(let i=1;i<np;i++) {
    sum+=primes[i];
    while(sum>=x) sum-=primes[lo++];
    actual+=i-lo+1;
    lower+=Math.min(i,Math.floor(max/primes[i]));
  }
  let upper=0, crude=0, primeTwo=0;
  for(let j=1;j*j<=max;j++) {
    const q=Math.floor(max/j), k=Math.max(0,q-(j-1));
    upper+=countPrimes(k); crude+=countPrimes(q);
    if(k>=2) primeTwo++;
  }
  if(!(lower<=actual && actual<=upper-primeTwo && upper<=crude))
    throw Error(JSON.stringify({x,lower,actual,upper,crude,primeTwo}));
  return {x,lower,actual,upperExcludingTwo:upper-primeTwo,upper,crude};
}
for(let x=0;x<=2048;x++) counts(x);
const probes=[100,1000,10000,100000,1000000,10000000,100000000].map(counts);
console.log(JSON.stringify({allCutoffsThrough:2048,probes},null,2));
