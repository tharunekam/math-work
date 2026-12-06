// Independently reproduce the five W844 prime counts with Lehmer's recurrence.
// The computation uses no special-leaf checkpoints, stored residues or expected ranks.
// Run this file with Node.js. The output is a numerical cross-check for the Lean certificates.
function primeCounts(inputs) {
  const isqrt = n => {let r=Math.floor(Math.sqrt(n));while((r+1)*(r+1)<=n)r++;while(r*r>n)r--;return r;};
  const icbrt = n => {let r=Math.floor(Math.cbrt(n));while((r+1)**3<=n)r++;while(r**3>n)r--;return r;};
  const limit=Math.max(32768,isqrt(Math.max(...inputs)));
  const composite=new Uint8Array(limit+1);
  for(let p=2;p*p<=limit;p++)if(!composite[p])for(let m=p*p;m<=limit;m+=p)composite[m]=1;
  const primes=[];const pi=new Uint32Array(limit+1);
  for(let n=2;n<=limit;n++){if(!composite[n])primes.push(n);pi[n]=primes.length;}
  const phiWidth=32768, phiRows=64;
  const table=Array.from({length:phiRows+1},()=>new Uint16Array(phiWidth));
  for(let n=0;n<phiWidth;n++)table[0][n]=n;
  for(let a=1;a<=phiRows;a++){const p=primes[a-1];for(let n=0;n<phiWidth;n++)table[a][n]=table[a-1][n]-table[a-1][Math.floor(n/p)];}
  const wheelModulus=30030;
  function phi(n,a){
    if(a<=phiRows&&n<phiWidth)return table[a][n];
    if(a===6)return Math.floor(n/wheelModulus)*table[6][wheelModulus]+table[6][n%wheelModulus];
    if(a===0)return n;
    if(n<=primes[a-1])return n===0?0:1;
    if(n<=limit&&primes[a]*primes[a]>n)return 1+pi[n]-a;
    return phi(n,a-1)-phi(Math.floor(n/primes[a-1]),a-1);
  }
  const cache=new Map();
  function count(n){
    if(n<=limit)return pi[n];
    const previous=cache.get(n);if(previous!==undefined)return previous;
    const a=pi[isqrt(isqrt(n))],b=pi[isqrt(n)],c=pi[icbrt(n)];
    let total=phi(n,a)+(b+a-2)*(b-a+1)/2;
    for(let i=a;i<b;i++){
      const q=Math.floor(n/primes[i]);total-=count(q);
      if(i<c){const stop=pi[isqrt(q)];for(let j=i;j<stop;j++)total-=count(Math.floor(q/primes[j]))-j;}
    }
    if(!Number.isSafeInteger(total))throw Error("unsafe arithmetic");
    cache.set(n,total);return total;
  }
  return {algorithm:"Lehmer prime counting",sieve_limit:limit,rows:inputs.map(n=>{const t=Date.now();const value=count(n);return {input:n,prime_count:value,milliseconds:Date.now()-t};}),cache_entries:cache.size};
}

const endpoints = [28006150079, 204778727327, 555157672301, 11092009835083, 30110134441897];
console.log(JSON.stringify(primeCounts(endpoints), null, 2));
