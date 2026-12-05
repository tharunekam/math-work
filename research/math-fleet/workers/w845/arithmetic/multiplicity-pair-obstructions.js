"use strict";
// Run with Node. All coefficients and search counts in this program are exact.
// The optional argument --quotient recomputes with formal series division
// using arbitrary-precision integers instead of the determinant recurrence.
const quotient = typeof process !== "undefined" && process.argv.includes("--quotient");
function need(ok) { if (!ok) throw new Error("certificate failed"); }
function checkCase(free, mask, maxHalfDegree, useQuotient) {
  const maxDegree = 2*maxHalfDegree+1;
  const odd = [1,3,5,7,9];
  const polynomial = new Int32Array(maxDegree+1);
  polynomial[0]=1;
  odd.forEach((k,i)=>{
    if (free.includes(k)) return;
    const s = (mask>>i)&1 ? -1 : 1;
    for (let j=maxDegree; j>=k; --j) polynomial[j]+=s*polynomial[j-k];
  });
  const parity=new Uint8Array(maxDegree+1);
  parity[0]=1;
  for (let k=1; k<=9; ++k)
    for (let d=k; d<=maxDegree; ++d) parity[d]^=parity[d-k];
  const factors=free.map(()=>new Int8Array(maxDegree+1));
  const prefix=[polynomial, ...free.map(()=>new Int32Array(maxDegree+1))];
  free.forEach((k,i)=>{
    factors[i][0]=1;
    if (k===1) factors[i][1]=1;
    prefix[i+1][0]=1;
    prefix[i+1][1]=prefix[i][1]+(k===1?1:0);
  });
  const q=prefix[prefix.length-1];
  need(q[0]===1 && q[1]===1);
  const u=new Int8Array(maxHalfDegree+1), v=new Int8Array(maxHalfDegree+1);
  u[0]=v[0]=1;
  const g=Array(maxHalfDegree+1).fill(0n);
  g[0]=1n;
  const counts=Array(maxHalfDegree+1).fill(0);
  const events=Array.from({length:maxHalfDegree+1},(_,n)=>{
    const result=[];
    free.forEach((k,i)=>{
      for (const d of [2*n,2*n+1]) if (d%k===0) result.push([i,d/k]);
    });
    return result;
  });
  function walk(n) {
    ++counts[n-1];
    if (n>maxHalfDegree) return;
    const even=2*n, odd=even+1;
    for (let word=0; word<2**events[n].length; ++word) {
      events[n].forEach(([i,j],t)=>factors[i][j]=(word>>t)&1 ? -1 : 1);
      free.forEach((k,i)=>{
        for (const d of [even,odd]) {
          let z=prefix[i][d];
          for (let e=k,j=1; e<=d; e+=k,++j)
            z+=factors[i][j]*prefix[i][d-e];
          prefix[i+1][d]=z;
        }
      });
      if (useQuotient) {
        let gu=0n, gv=0n;
        for (let i=1; i<=n; ++i) {
          gu+=BigInt(q[2*i])*g[n-i];
          gv+=BigInt(q[2*i+1])*g[n-i];
        }
        for (let a=-parity[even]; a<=parity[even]; a+=2) {
          g[n]=BigInt(a)-gu;
          const b=gv+g[n];
          if (b===BigInt(parity[odd]) || b===-BigInt(parity[odd])) walk(n+1);
        }
      } else {
        let drift=0;
        for (let i=1; i<=n; ++i)
          drift+=q[2*i+1]*u[n-i]-q[2*i]*v[n-i];
        for (let a=-parity[even]; a<=parity[even]; a+=2) {
          const b=a+drift;
          if (Math.abs(b)!==parity[odd]) continue;
          u[n]=a; v[n]=b;
          walk(n+1);
        }
      }
    }
  }
  walk(1);
  return {through:maxHalfDegree*2+1, counts, nodes:counts.reduce((a,b)=>a+b,0)};
}

function run(alternative) {
  const first=checkCase([3,5,7,9],0,21,alternative);
  need(first.nodes===23840 && first.counts[21]===0 && first.counts[20]>0);
  const other=[];
  for (let mask=0; mask<32; mask+=2) {
    const c=checkCase([1],mask,53,alternative);
    need(c.counts[53]===0);
    other.push([mask,c.nodes,c.counts.findIndex(n=>n===0)]);
  }
  need(other.map(row=>row[1]).join(",")==="16774,75164,11391,19881,3363,98203,3937,211190,32579,6894,47442,3665,55100,2506,4710,15941");
  return {firstRow:first,otherOddRows:other};
}
console.log(JSON.stringify(run(quotient)));
