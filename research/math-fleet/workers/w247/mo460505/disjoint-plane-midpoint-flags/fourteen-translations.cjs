'use strict';
const assert = require('node:assert/strict');

function minimumPartitionCosts(q, limit) {
  let pairs = Infinity, weighted = Infinity;
  for (let twos = 0; twos <= limit; twos++) {
    for (let threes = 0; twos + threes <= limit; threes++) {
      for (let fives = 0; twos + threes + fives <= limit; fives++) {
        if (2 * twos + 3 * threes + 5 * fives !== q) continue;
        const z = twos + threes + fives;
        const k = twos + 3 * threes + 10 * fives;
        pairs = Math.min(pairs, k);
        weighted = Math.min(weighted, 6 * k + 5 * z - q);
      }
    }
  }
  return {pairs, weighted};
}
function affordable(q, r, ordinaryLimit, specialLimit, specialCount) {
  const v = 13 - r, u = 13 - v, residual = 66 - q - v;
  const single = 13 - 2 * r;
  if (specialCount > single) return false;
  let pairs = 2 * q * r, weighted = 5 * q * u + 12 * q * r;
  for (const [n, limit] of [[specialCount, specialLimit],
                           [single - specialCount, ordinaryLimit]]) {
    if (!n) continue;
    const cost = minimumPartitionCosts(q, limit);
    pairs += n * cost.pairs;
    weighted += n * cost.weighted;
  }
  return 2 * pairs <= q * (q - 1) &&
         weighted <= 3 * q * (q - 1) + 13 * residual;
}
function profiles(q, h, degrees) {
  const ord = 13 - Math.ceil(12 / (h-2));
  const mix = Math.min(ord, 13 - Math.ceil((h-1)/2));
  const all=[], outside=[], inside=[];
  for (const r of degrees) {
    if (!affordable(q,r,ord,ord,0)) continue;
    all.push(r);
    if (affordable(q,r,ord,mix,Math.max(0,h-r,2*h-13))) outside.push(r);
    for (let d=0;d<=Math.min(r,Math.floor((h-1)/2));d++) {
      const count=Math.max(0,14-h-2*(r-d));
      if (affordable(q,r,ord,Math.min(ord,13-(h-1-d)),count)) inside.push([r,d]);
    }
  }
  return all.length && outside.length && inside.length ? {h,q,all,outside,inside} : null;
}
const integers=n=>Array.from({length:n},(_,i)=>i);
function batches(quantities,degrees,firstH=4,lastH=13) {
  const out=[];
  for(let h=firstH;h<=lastH;h++) for(const q of quantities) {
    const row=profiles(q,h,degrees); if(row) out.push(row);
  }
  return out;
}
const intersecting=batches([25,30,35],integers(7));
const disjoint=batches(integers(11).map(i=>5*(i+1)),[0,1]);
const noLines=batches(integers(40).map(i=>14+i),[0],3,6)
  .filter(row=>row.q*(row.q-14)%3===0 && row.q!==14);
assert.deepEqual(intersecting.map(p=>[p.h,p.q]),
  [[5,25],[6,25],[6,30],[6,35],[7,30],[7,35],[8,25],[9,25]]);
assert.deepEqual(disjoint.map(p=>[p.h,p.q]),[[5,20],[5,25],[6,20],[6,25]]);
console.log(JSON.stringify({intersecting,disjoint,noLines},null,2));
