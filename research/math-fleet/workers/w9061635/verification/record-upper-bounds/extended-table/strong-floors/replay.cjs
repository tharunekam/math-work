"use strict";

// Independent pronic tests for the finite prime-support windows. The first
// traversal picks primes increasingly. The second traverses by explicit
// include/skip edges and discards square discriminants with modular masks
// before an exact BigInt Newton square root.
function prime(n) {
  if (n < 2) return false;
  for (let d = 2; d*d <= n; ++d) if (n % d === 0) return false;
  return true;
}
function sqrt(n) {
  if (n < 2n) return n;
  let x = 1n << BigInt((n.toString(2).length+1) >> 1);
  while (true) {
    const y = (x+n/x) >> 1n;
    if (y >= x) return x;
    x = y;
  }
}
const screenPrimes = [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,
  83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181];
const squareMasks = screenPrimes.map(p => {
  let mask = 0n;
  for (let r=0; r<p; r++) mask |= 1n<<BigInt(r*r % p);
  return [BigInt(p),mask];
});
function check(k, ratio) {
  const primes = [];
  for (let p=2; primes.length<k; p++) if (prime(p)) primes.push(p);
  const pLast = primes[k-1], pPrevious = primes[k-2];
  const primorial = primes.reduce((v,p) => v*BigInt(p),1n);
  const upper = (sqrt(4n*primorial*BigInt(ratio)+1n)-1n)/2n;
  const cap = upper*(upper+1n);
  const maxPrime = Number(cap/(primorial/BigInt(pLast)));
  for (let p=pLast+1; p<=maxPrime; p++) if (prime(p)) primes.push(p);
  const prefix=[1n];
  for (const p of primes) prefix.push(prefix[prefix.length-1]*BigInt(p));
  function evaluate(mode) {
    let supports=0, multiples=0, hits=0;
    const signature={xor:0n,sum:0n};
    const word=(1n<<64n)-1n;
    function leaf(d) {
      supports++;
      for (let v=d; v<=cap; v+=d) {
        multiples++;
        const mixed=(v ^ (v>>64n) ^ (v>>128n) ^ (v>>192n) ^ (v>>256n)) & word;
        signature.xor ^= mixed;
        signature.sum = (signature.sum+mixed)&word;
        const z=4n*v+1n;
        if (mode===2 && squareMasks.some(([p,mask]) => (mask & (1n<<(z%p)))===0n)) continue;
        const rt=sqrt(z);
        if (rt*rt===z) hits++;
      }
    }
    function choose(i,j,d) {
      if (j===0) {leaf(d); return;}
      for (let h=i; h+j<=primes.length; h++) {
        if (d*(prefix[h+j]/prefix[h])>cap) break;
        choose(h+1,j-1,d*BigInt(primes[h]));
      }
    }
    function binary(i,j,d) {
      if (j===0) {leaf(d); return;}
      if (i+j>primes.length || d*prefix[i+j]>cap*prefix[i]) return;
      binary(i+1,j,d);
      binary(i+1,j-1,d*BigInt(primes[i]));
    }
    if (mode===1) choose(0,k,1n); else binary(0,k,1n);
    return {supports,multiples,hits,
      xor:signature.xor.toString(16).padStart(16,"0"), sum:signature.sum.toString(16).padStart(16,"0")};
  }
  const choosing=evaluate(1), binary=evaluate(2);
  if (JSON.stringify(choosing)!==JSON.stringify(binary) || choosing.hits)
    throw Error("candidate totals or square status differ at k="+k);
  if (!(cap<=BigInt(ratio)*primorial && (upper+1n)*(upper+2n)>BigInt(ratio)*primorial))
    throw Error("invalid upper bound");
  return {n:k-1,k,ratio,previousPrime:pPrevious, lastPrime:pLast,
    primorial:String(primorial),lowerBound:String(upper), indexCap:String(cap),maxPrime,
    exact:choosing,independent:binary};
}
function run() {
  const rows=[];
  for(let ratio of [2,4]) for (let k=25;k<=35;k++) rows.push(check(k,ratio));
  return rows;
}
if (typeof module !== "undefined") {
  if (require.main===module) console.log(JSON.stringify(run(),null,2));
  module.exports={run,check};
}
