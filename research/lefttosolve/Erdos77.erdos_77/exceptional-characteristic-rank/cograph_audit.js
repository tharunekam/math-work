// Exact independent arithmetic for the twelve-level Ramsey argument.
'use strict';

function choose(n,k) {
  if (k<0 || k>n) return 0n;
  let c=1n;
  for (let j=1; j<=k; j++) c=c*BigInt(n-k+j)/BigInt(j);
  return c;
}

function requireTrue(condition, reason) {
  if (!condition) throw new Error(reason);
}

requireTrue(65n**65n < 4n*64n**65n, 'constant');
let binomialCases=0;
for (let k=3; k<=2048; k++) {
  const q=Math.ceil(k/64), u=q-1;
  requireTrue(choose(k+u-1,u)**8n < 2n**BigInt(k), 'Ramsey width '+k);
  requireTrue(64*q>=k, 'leaf union '+k);
  binomialCases++;
}

// For every possible recursively colored complete binary tree, keep just
// its achievable (clique size, independent size) pair, discarding pairs
// dominated coordinatewise by another attainable pair after each round.
// Domination is preserved under both possible joins.
let frontier=[[1,1]], levels=[];
for (let i=0; i<=12; i++) {
  const leaves=2**i;
  for (const [w,a] of frontier) requireTrue(w*a>=leaves,'product');
  levels.push({depth:i,leaves,paretoPairs:frontier.length,
    minimumLargestSide:Math.min(...frontier.map(([w,a])=>Math.max(w,a)))});
  if (i===12) break;
  const vals=new Map();
  for(const [w,a] of frontier) for(const [v,b] of frontier) {
    for(const [x,y] of [[w+v,Math.max(a,b)],[Math.max(w,v),a+b]]) {
      vals.set(x,Math.min(vals.get(x) ?? Infinity,y));
    }
  }
  let best=Infinity;
  frontier=[...vals].sort((a,b)=>a[0]-b[0]).filter(([,y])=>{
    if(y>=best)return false;
    best=y;
    return true;
  });
}
requireTrue(levels[12].minimumLargestSide===64,'depth 12 threshold');
console.log(JSON.stringify({binomialCases,constantLeft:(65n**65n).toString(),
  constantRight:(4n*64n**65n).toString(),levels},null,2));
