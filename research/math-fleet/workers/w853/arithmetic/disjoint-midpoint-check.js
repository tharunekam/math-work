"use strict";
// Scale every entry by four so all updates and inequalities use integers.
function permanent(a) {
  const n = a.length, count = 2 ** n;
  const dp = Array(count).fill(0n), size = new Uint8Array(count);
  dp[0] = 1n;
  for (let mask = 1; mask < count; ++mask) {
    size[mask] = 1 + size[mask & (mask - 1)];
    const row = a[size[mask] - 1];
    for (let bits = mask; bits; bits &= bits - 1) {
      const bit = bits & -bits;
      dp[mask] += row[31 - Math.clz32(bit)] * dp[mask ^ bit];
    }
  }
  return dp[count - 1];
}
function makeMatrix(n, packed) {
  const a = Array.from({length:n}, (_,i)=>Array.from({length:n},(_,j)=>4n*BigInt(Math.abs(i-j))));
  packed.forEach(([i,k])=>{
    const s=BigInt(k);
    for (const [u,v,amount] of [[i,i+1,s],[i+1,i+2,s],[i,i+2,-2n*s]]) {
      a[u][v]+=amount; a[v][u]+=amount;
    }
  });
  return a;
}
function run(n) {
  const cache = new Map(); let updates=0, strict=0;
  function value(set) {
    const key=set.slice().sort(([i],[j])=>i-j).map(x=>x.join(":")).join(",");
    if(!cache.has(key)) cache.set(key,permanent(makeMatrix(n,set)));
    return cache.get(key);
  }
  function visit(set,start) {
    const a=makeMatrix(n,set), old=value(set);
    for(let i=0;i+2<n;++i) {
      if(set.some(([j])=>Math.abs(i-j)<3)) continue;
      const exterior = a.filter((_,j)=>j<i||j>i+2).map(row=>row.filter((_,j)=>j<i||j>i+2));
      const reduced=permanent(exterior);
      for(const k of [1,2]) {
        const gain=value(set.concat([[i,k]]))-old;
        const rhs=BigInt(4*k*(16-4*k-k*k))*reduced;
        // 4^n times 4s(1-s-s^2) per(B), with s=k/4 and B scaled by 4^(n-3).
        if(gain<rhs || ((gain>0n)!==(n!==4))) throw Error(JSON.stringify({n,i,k,set}));
        ++updates; if(gain>0n) ++strict;
      }
    }
    for(let i=start;i+2<n;++i) for(const k of [1,2]) visit(set.concat([[i,k]]),i+3);
  }
  visit([],0);
  return {n,configurations:cache.size,updates,strict};
}
const result=Array.from({length:9},(_,i)=>run(i+3));
console.log(JSON.stringify(result,null,2));
