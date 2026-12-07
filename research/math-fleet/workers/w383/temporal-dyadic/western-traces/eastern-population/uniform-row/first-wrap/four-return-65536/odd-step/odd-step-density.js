'use strict';

function count(size, chosen) {
  const bit = i => (chosen >>> (i % size)) & 1;
  let triples = 0;
  for (let start = 0; start < size; ++start) {
    for (let step = 1; step < size; step += 2) {
      triples += bit(start) * bit(start+step) * bit(start+2*step);
    }
  }
  return triples;
}

function sweep(size) {
  const min = Array(size+1).fill(Infinity);
  const multiplicity = Array(size+1).fill(0);
  for (let chosen = 0; chosen < 2 ** size; ++chosen) {
    let n = chosen, card = 0;
    while (n) { n &= n-1; ++card; }
    const value = count(size,chosen);
    if (value < min[card]) { min[card] = value; multiplicity[card] = 0; }
    if (value === min[card]) ++multiplicity[card];
  }
  for (let k=0; k<=size; ++k) {
    const sharp = (size/2) * Math.max(0,k-size/2,3*k-2*size);
    if (min[k] !== sharp) throw Error('Extremal density mismatch');
  }
  return {period:size,testedSubsets:2**size,minimumOrderedTriples:min,minimumMultiplicity:multiplicity};
}

function replay() { return [4,8,12,16].map(sweep); }
module.exports = {replay};
if (require.main === module) {
  require('node:assert/strict').deepEqual(replay(),require('./odd-step-density-receipt.json'));
  console.log('Verified the sharp minimum for every subset at periods 4, 8, 12 and 16.');
}
