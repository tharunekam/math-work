"use strict";

// The constant term in every row is one. A free row has arbitrary
// positive-index signs. Each remaining row has a_k(j) = a_k(1)^j.
function enumerate(freeWeights, horizon, limit = Infinity, direct = false) {
  if (!Number.isSafeInteger(horizon) || horizon < 1 || horizon > 150) throw Error("invalid horizon");
  const free = new Set(freeWeights);
  if (free.size !== freeWeights.length || [...free].some(k => !Number.isInteger(k) || k < 1 || k > 9)) throw Error("invalid weights");
  const signs = Array.from({length:10}, () => new Int8Array(horizon+1));
  const partial = Array.from({length:10}, () => new Float64Array(horizon+1));
  const counts = Array(horizon+1).fill(0);
  const unsigned = Array(horizon+1).fill(0);
  unsigned[0]=1;
  for (let k=1; k<=9; k++) {
    for (let n=k; n<=horizon; n++) unsigned[n]+=unsigned[n-k];
  }
  if (!unsigned.every(Number.isSafeInteger)) throw Error("insufficient integer precision");
  for (let k=0;k<=9;k++) signs[k][0]=partial[k][0]=1;
  counts[0]=1;
  const delta = Array.from({length:horizon+1},()=>new Float64Array(10));
  const activeAt = Array.from({length:horizon+1},(_,n) => {
    const active=[];
    for (let k=1;k<=9;k++) if (n===k || (free.has(k) && n%k===0)) active.push(k);
    return active;
  });
  let visits=0, capped=false, best=0, witness=null;
  function visit(n) {
    if (++visits>limit) { capped=true; return; }
    const baseline=delta[n], active=activeAt[n];
    let sum=0;
    for (let k=1;k<=9;k++) {
      let value=0;
      if (free.has(k) || direct) {
        for (let j=1;k*j<n;j++) {
          const sign=free.has(k) ? signs[k][j] : (j%2 ? signs[k][1] : 1);
          value+=sign*partial[k-1][n-k*j];
        }
        if (!free.has(k) && n%k===0 && n>k) value+=(n/k)%2 ? signs[k][1] : 1;
      } else if (n>k) value=signs[k][1]*partial[k][n-k];
      baseline[k]=value;
      sum+=value;
    }
    const masks=n===1 ? 1 : 2**active.length;
    for (let mask=0;mask<masks;mask++) {
      let coefficient=sum;
      for (let j=0;j<active.length;j++) {
        const k=active[j], s=(mask>>j)&1 ? -1 : 1;
        signs[k][n/k]=s;
        coefficient+=s;
      }
      if (Math.abs(coefficient)>1) continue;
      let running=0;
      for (let k=1;k<=9;k++) {
        running+=baseline[k];
        if (n===k || (free.has(k) && n%k===0)) running+=signs[k][n/k];
        partial[k][n]=running;
      }
      counts[n]++;
      if (n>best) {
        best=n;
        witness=signs.slice(1).map((row,i)=>Array.from({length:Math.floor(n/(i+1))},(_,j)=>
          (free.has(i+1) ? row[j+1] : ((j+1)%2 ? row[1] : 1))===1 ? "+" : "-").join(""));
      }
      if (n<horizon) visit(n+1);
      if (capped) return;
    }
  }
  visit(1);
  return {free_weights:[...free], horizon,capped,visits,best,counts,witness};
}
module.exports={enumerate};

if (require.main===module) {
  const results=[];
  for(let i=1;i<=7;i++) for(let j=i+1;j<=8;j++) for(let k=j+1;k<=9;k++) {
    const weights=[i,j,k];
    const fast=enumerate(weights,94);
    const independentExpansion=enumerate(weights,94,Infinity,true);
    if(JSON.stringify(fast)!==JSON.stringify(independentExpansion))throw Error("recurrences disagree");
    results.push(fast);
  }
  process.stdout.write(JSON.stringify(results,null,2)+"\n");
}
