import assert from 'node:assert/strict';

const X=1000000, maxRank=10, B=3;
const prime=new Uint8Array(X+B+1).fill(1);
prime[0]=prime[1]=0;
for (let p=2;p*p<=X+B;p++) if (prime[p]) {
  for(let n=p*p;n<=X+B;n+=p) prime[n]=0;
}
const primes=[];
for(let p=3;p<=X+B;p+=2) if (prime[p]) primes.push(p);
const fib=[0,1];
while (fib.at(-1)<=X+B) fib.push(fib.at(-1)+fib.at(-2));
const shifts=new Set();
for(let s=2;s<fib.length;s++) for(let t=2;t<fib.length;t++) {
  const h=fib[s]+fib[t]**2;
  if(h<=X+B && (fib[s]%2 || fib[t]%2)) shifts.add(h);
}
const four=new Set([...shifts].filter(h=>[1,2,3].every(d=>shifts.has(h+d))));
const shifts4=new Set([2,3,4,...fib.slice(4).filter(f=>f%2 && f*f<=X).map(f=>f*f)]);
assert.deepEqual([...four].filter(h=>h<=X).sort((a,b)=>a-b),[...shifts4].sort((a,b)=>a-b));
const result={};
for(const [name,C,width] of [['one',shifts,0],['four',four,3]]) {
  const byRank=Array(maxRank+1).fill(0);
  let count=0;
  for(let n=5;n<=X;n++) {
    while(count<primes.length && primes[count]<=n+width) count++;
    for(let k=1;k<=Math.min(maxRank,count);k++){
      if(C.has(n-primes[count-k])) {byRank[k]++;break;}
    }
  }
  // Independent count of the nearest-prime case by partition into predecessor intervals.
  const hs=[...C].sort((a,b)=>a-b);
  let fromGaps=0;
  for(let j=0;j<primes.length;j++) {
    const p=primes[j];
    const right=Math.min(X,(primes[j+1]??(X+width+1))-1-width)-p;
    for(const h of hs) {
      if(h>right) break;
      if(p+h>=5) fromGaps++;
    }
  }
  assert.equal(byRank[1],fromGaps);
  result[name]={exactFirstRanks:byRank.slice(1),nearestByPrimeGaps:fromGaps};
}
console.log(JSON.stringify({X,result},null,2));
