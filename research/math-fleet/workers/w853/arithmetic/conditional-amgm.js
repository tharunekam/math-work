"use strict";

// Fix the images of a chosen list of rows in each group of derangements.
// Rook inclusion-exclusion counts the remaining completions exactly.
function makeConditionalBound(n, fixedRows) {
  if (!Number.isInteger(n) || n < 3 || n > 20 || fixedRows.length > n - 2 ||
      new Set(fixedRows).size !== fixedRows.length || fixedRows.some(i => !Number.isInteger(i) || i < 0 || i >= n)) throw Error("bad dimensions");
  const factorial = [1n], binomial = [[1n]];
  for (let m = 1; m <= n; m++) {
    factorial[m] = factorial[m-1] * BigInt(m);
    binomial[m] = Array.from({length:m+1}, (_, j) => (binomial[m-1][j] || 0n) + (binomial[m-1][j-1] || 0n));
  }
  const completions = Array.from({length:n+1}, (_, m) => Array.from({length:m+1}, (_, a) => {
    let x = 0n;
    for (let j=0; j<=a; j++) x += (j%2 ? -1n : 1n)*binomial[a][j]*factorial[m-j];
    return x;
  }));
  const log = Array.from({length:n}, (_, k) => k === 0 ? 0n : BigInt((BigInt(k)**1024n).toString(2).length-1));
  const roots = Array.from({length:1024}, (_, k) => {
    const power = 1n << BigInt(16384+k);
    let v = BigInt(Math.floor(2**(16+k/1024)));
    while (v**1024n > power) v--;
    while ((v+1n)**1024n <= power) v++;
    return v;
  });
  const groups=[], perm=[], rowSet=new Set(fixedRows), colSet=new Set();
  function record() {
    const openRows=[], openCols=[];
    for(let i=0;i<n;i++) {
      if(!rowSet.has(i))openRows.push(i);
      if(!colSet.has(i))openCols.push(i);
    }
    const m=openRows.length, a=openRows.filter(i=>!colSet.has(i)).length, count=completions[m][a];
    if (!count) return;
    const weights=Array(n).fill(0n);
    for(let i=0;i<perm.length;i++)weights[Math.abs(fixedRows[i]-perm[i])]+=count;
    for(let r of openRows)for(let c of openCols)if(r!==c) {
      const aa=a-Number(!colSet.has(r))-Number(!rowSet.has(c));
      weights[Math.abs(r-c)]+=completions[m-1][aa];
    }
    if(weights.reduce((x,y)=>x+y,0n)!==BigInt(n)*count)throw Error("incorrect group multiplicities");
    const order=Array.from({length:n-1},(_,i)=>i+1).sort((i,j)=>weights[i]>weights[j]?-1:weights[i]<weights[j]?1:0);
    groups.push({count,weights,order});
  }
  function build(i) {
    if(i===fixedRows.length){record();return;}
    for(let c=0;c<n;c++)if(c!==fixedRows[i]&&!colSet.has(c)){
      colSet.add(c);perm.push(c);build(i+1);perm.pop();colSet.delete(c);
    }
  }
  build(0);
  if(groups.reduce((s,g)=>s+g.count,0n)!==completions[n][n])throw Error("derangement total");
  function lower(f, next) {
    let out=0n;
    for(const {count,weights,order} of groups) {
      let remaining=next, sum=0n;
      for(let d of order)sum+=weights[d]*log[f[d]||remaining++];
      const x=sum/count;
      out+=(count*roots[Number(x%1024n)] << (x/1024n)) >> 16n;
    }
    return out;
  }
  function certifiedTest(threshold) {
    if(threshold<=0n)throw Error("positive threshold required");
    const scale=2**30, limit=BigInt(scale), maxLog=log[n-1]*BigInt(n), logs=log.map(Number);
    const floors=new Map(), unique=new Map();
    for(const group of groups) {
      if(group.count*maxLog >= 2n**52n)throw Error("use the BigInt lower-bound method for this dimension");
      const signature=group.weights.join(",");
      if(!unique.has(signature))unique.set(signature,{...group,copies:0});
      unique.get(signature).copies++;
    }
    const fast=[];
    for(const {count,weights,order,copies} of unique.values()){
      const key=String(count);
      if(!floors.has(key)){
        const floor=new Uint32Array(Number(maxLog)+1);
        for(let t=0;t<floor.length;t++){
          const v=((count*roots[t%1024] << BigInt(Math.floor(t/1024))) * limit)/(threshold*65536n);
          floor[t]=v>limit?scale+1:Number(v);
        }
        floors.set(key,floor);
      }
      fast.push({counts:order.map(d=>Number(weights[d])),order,count:Number(count),floor:floors.get(key),copies});
    }
    return (f,next)=>{
      let total=0;
      for(const {counts,order,count,floor,copies} of fast){
        let sum=0,w=next;
        for(let j=0;j<order.length;j++)sum+=counts[j]*logs[f[order[j]]||w++];
        let t=Math.floor(sum/count);
        if(t*count>sum)t--;
        total+=copies*floor[t];
        if(total>scale)return true;
      }
      return false;
    };
  }
  return {lower,certifiedTest,groupCount:groups.length};
}
module.exports={makeConditionalBound};