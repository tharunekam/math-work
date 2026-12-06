'use strict';

// Unreduced intersection histograms use physical multiplicities and include the diagonal.
function choose(n, k) {
  if (k < 0 || k > n) return 0n;
  let value = 1n;
  for (let i = 1; i <= k; i++) value = value * BigInt(n - i + 1) / BigInt(i);
  return value;
}

function fraction(numerator, denominator = 1n) {
  let a = numerator < 0n ? -numerator : numerator;
  let b = denominator;
  while (b !== 0n) [a, b] = [b, a % b];
  return [numerator / a, denominator / a];
}

function distribution(q) {
  return [0, 401 - 6*q, 276 + 12*q, 154, 488 - 12*q, 6*q,
    0, 0, 0, 0, 0, 0, 0, 1].map(BigInt);
}

function harmonicEnergies(q) {
  const counts = distribution(q);
  const energy = [];
  for (let j = 0; j <= 13; j++) {
    const moment = counts.reduce((sum, a, s) => sum + a * choose(s, j), 0n);
    let [num, den] = fraction(moment);
    for (let l = 0; l < j; l++) {
      const factor = choose(13 - l, j - l) * choose(66 - j - l, 13 - j);
      const [x, y] = energy[l];
      [num, den] = fraction(num*y - factor*den*x, den*y);
    }
    energy.push(fraction(num, den * choose(66 - 2*j, 13 - j)));
  }
  return energy;
}

function localDoubles() {
  const cyclic = [];
  for (let i = 0; i < 13; i++) {
    for (const base of [[0,1,4], [0,2,7]]) {
      cyclic.push(base.map(x => (i + x) % 13).sort((a,b) => a - b));
    }
  }
  const trade = new Set(['0,1,4','0,2,7','2,4,9','1,7,9']);
  const other = cyclic.filter(line => !trade.has(line.join(',')))
    .concat([[1,4,9], [2,7,9], [0,1,7], [0,2,4]]);
  return [cyclic, other].map(model => {
    const counts = {};
    for (let root = 0; root < 13; root++) {
      const dirs = model.filter(line => line.includes(root));
      const triples = new Map();
      for (const line of model.filter(line => !line.includes(root))) {
        const key = line.map(x => dirs.findIndex(d => d.includes(x))).sort().join(',');
        triples.set(key, (triples.get(key) || 0) + 1);
      }
      if ([...triples.values()].some(n => n > 2)) throw new Error('Local multiplicity above two');
      const doubles = [...triples.values()].filter(n => n === 2).length;
      counts[doubles] = (counts[doubles] || 0) + 1;
    }
    return counts;
  });
}

for (let q = 0; q <= 26; q++) {
  const counts = distribution(q);
  for (const [j, want] of [1319, 3367, 3666, 2106 + 12*q].entries()) {
    const actual = counts.slice(0,13).reduce((sum, a, s) => sum + a*choose(s,j), 0n);
    if (actual !== BigInt(want)) throw new Error('Incorrect per-plane binomial moment');
  }
  const energies = harmonicEnergies(q);
  if (energies.some(([num], j) => j === 1 || j === 2 ? num !== 0n : num <= 0n)) {
    throw new Error('Johnson positivity failure');
  }
}
const endpointEnergies = Object.fromEntries([0,26].map(q =>
  [q, harmonicEnergies(q).map(([num,den]) => num.toString() + '/' + den.toString())]));
console.log(JSON.stringify({
  testedIntegralSecondLiftCounts: 27,
  supportMultiplicityUpperBound: 2,
  nineNeighborDegreeUpperBound: 17,
  localRootCountsByDoubledDirectionTriples: localDoubles(),
  endpointEnergies
}, null, 2));
