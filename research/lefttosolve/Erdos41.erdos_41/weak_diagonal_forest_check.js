"use strict";

function profile(row) {
  const sums = new Map(), diagonal = new Map();
  for (let i = 0; i < row.length; i++) {
    diagonal.set(3*row[i], i);
    for (let j = i; j < row.length; j++) {
      for (let k = j; k < row.length; k++) {
        if (i === k) continue;
        const sum = row[i]+row[j]+row[k];
        if (sums.has(sum)) return null;
        sums.set(sum,k);
      }
    }
  }
  const parents = Array(row.length).fill(-1);
  for (const [sum,i] of diagonal) if (sums.has(sum)) {
    const j = sums.get(sum);
    if (j <= i) throw Error("a nonconstant triple has its maximum above its mean");
    parents[i] = j;
  }
  return parents;
}

function verify(upTo) {
  let accepted=0, withDiagonal=0, internalPaths=0, maximumSize=0;
  for (let mask=0; mask < 2**(upTo+1); mask++) {
    const row = Array.from({length:upTo+1}, (_,i)=>i).filter(i=>(mask>>>i)&1);
    const p = profile(row);
    if (p === null) continue;
    accepted++;
    if (p.some(i=>i>=0)) withDiagonal++;
    if (p.some(i=>i>=0 && p[i]>=0)) internalPaths++;
    maximumSize=Math.max(maximumSize,row.length);
    const bits = Array(p.length).fill(0);
    for (let i=p.length-1; i>=0; i--) if (p[i]>=0) bits[i]=1-bits[p[i]];
    const enc = row.map((a,i)=>4*a+bits[i]);
    const tested = new Set();
    for (let i=0; i<enc.length; i++) for (let j=i; j<enc.length; j++)
      for (let k=j;k<enc.length;k++) {
        const v=enc[i]+enc[j]+enc[k];
        if (tested.has(v)) throw Error("encoding failed for "+row);
        tested.add(v);
      }
  }
  return {up_to:upTo, tested_subsets:2**(upTo+1), accepted, with_diagonal_competitor:withDiagonal,
          with_path_of_length_two:internalPaths, maximum_accepted_size:maximumSize};
}

if (typeof require !== "undefined" && require.main === module)
  console.log(JSON.stringify(verify(Number(process.argv[2]||16)),null,2));
