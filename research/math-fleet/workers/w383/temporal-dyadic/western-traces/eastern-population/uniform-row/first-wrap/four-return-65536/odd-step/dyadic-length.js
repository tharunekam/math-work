'use strict';

function count(mask, n, length) {
  let total=0;
  for (let x=0;x<n;x++) for (let d=1;d<n;d+=2) {
    let inside=1;
    for (let t=0;t<length;t++) inside &= (mask >>> ((x+t*d)%n)) & 1;
    total+=inside;
  }
  return total;
}

function replay() {
  const receipts=[];
  for (const n of [8,16]) for (const m of [2,4,8]) {
    const q=n/m, denominator=n*(n/2);
    let spanningFree=0, maxSpanningCount=0;
    for (let mask=0;mask<2**n;mask++) {
      const h=Array(m).fill(0);
      for (let i=0;i<n;i++) h[i%m]+=(mask>>>i)&1;
      const size=h.reduce((a,b)=>a+b,0), triples=count(mask,n,m);
      const sum=h.reduce((s,here)=>s+here*Math.max(0,size-here-q*(m-2)),0);
      if (triples*m*q*q < denominator*sum) throw Error('Conditional lower bound failure');
      if (triples===0 && h.every(x=>x>0)) {
        if (size*(m-1)>n*(m-2)) throw Error('Missing residue conclusion failed');
        spanningFree++; maxSpanningCount=Math.max(maxSpanningCount,size);
      }
    }
    receipts.push({period:n,progressionLength:m,testedSets:2**n,spanningFree,maxSpanningCount});
  }
  return receipts;
}

module.exports = {replay};
if (require.main===module) {
  require('node:assert/strict').deepEqual(replay(),require('./dyadic-length-receipt.json'));
  console.log('Verified the conditional progression bounds at three dyadic lengths.');
}
