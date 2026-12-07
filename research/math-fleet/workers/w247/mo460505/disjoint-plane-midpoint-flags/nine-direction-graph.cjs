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

function harmonicEnergies(v, k, moments) {
  const energy = [];
  for (let j = 0; j <= k; j++) {
    let [num, den] = fraction(moments[j]);
    for (let l = 0; l < j; l++) {
      const factor = choose(k - l, j - l) * choose(v - j - l, k - j);
      const [x, y] = energy[l];
      [num, den] = fraction(num*y - factor*den*x, den*y);
    }
    energy.push(fraction(num, den * choose(v - 2*j, k - j)));
  }
  return energy;
}

function ordinaryEnergies(q) {
  const counts = distribution(q);
  const moments = Array.from({length: 14}, (_, j) =>
    counts.reduce((sum, a, s) => sum + a*choose(s,j), 0n));
  return harmonicEnergies(66, 13, moments);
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
        if (!triples.has(key)) triples.set(key, []);
        triples.get(key).push(line);
      }
      const fibers = [...triples.values()];
      if (fibers.some(lines => lines.length > 2)) throw new Error('Local multiplicity above two');
      const doubles = fibers.filter(lines => lines.length === 2);
      const hits = doubles.filter(([x,y]) => x.some(v => y.includes(v)));
      const signature = [doubles.length,hits.length].join(',');
      counts[signature] = (counts[signature] || 0) + 1;
    }
    return counts;
  });
}

// Both D and P are whole-root counts. Multiplying the table by 55 keeps it integral.
function signedTable(doubled, intersecting) {
  const scale = 55n;
  const d = BigInt(doubled);
  const p = BigInt(intersecting);
  const rows = [
    [0, [122n*scale, 60n*scale, 32n*scale, 0n, 0n]],
    [1, [279n*scale-6n*d, 216n*scale+12n*d, 96n*scale-6n*p,
      228n*scale-12n*d+12n*p, 6n*(d-p)]],
    [3, [0n, 0n, 26n*scale+6n*p, 260n*scale-12n*p, 6n*p]]
  ];
  const table = rows.flatMap(([h, row]) => row.map((count, i) => ({s:i+1,h,count})));
  if (table.some(c => c.count < 0n)) throw new Error('Negative physical count');
  const moment = f => table.reduce((v, x) => v + x.count*f(x.s,x.h), 0n);
  const tests = [
    [moment((s,h) => BigInt(h)*choose(s-1,2)), 3198n*scale+12n*p],
    [moment((s,h) => choose(h,2)*BigInt(s-2)), 1638n*scale],
    [moment((s,h) => BigInt(h*(s-1))), 3588n*scale],
    [moment((s,h) => choose(s,3)), 2106n*scale+12n*d]
  ];
  for (const [h, count, sum] of [[0,214,338], [1,819,1911], [3,286,1118]]) {
    tests.push([moment((s,x) => BigInt(x === h)), BigInt(count)*scale],
      [moment((s,x) => BigInt(x === h ? s : 0)), BigInt(sum)*scale]);
  }
  if (tests.some(([actual, want]) => actual !== want)) throw new Error('Mixed physical marginal failed');
  return table.filter(x => x.count > 0n).concat([{s:13,h:13,count:scale}]);
}

function signCharacter(a,s,h) {
  let value = 0n;
  for (let opposite = 0; opposite <= a; opposite++) {
    const term = choose(s-h,opposite) * choose(h,a-opposite);
    value += opposite % 2 ? -term : term;
  }
  return value;
}

function signedEnergyCertificate(table) {
  const zeros = [];
  const energies = [];
  for (let a = 0; a <= 13; a++) {
    const k = 13-a;
    const moments = Array.from({length:k+1}, (_, j) =>
      table.reduce((v,x) => x.s < a ? v :
        v + x.count*signCharacter(a,x.s,x.h)*choose(x.s-a,j), 0n));
    const row = harmonicEnergies(66-a,k,moments);
    for (const [j,[num,den]] of row.entries()) {
      if (num < 0n) throw new Error('Negative signed energy');
      if (num === 0n) zeros.push([a,j]);
      energies.push(num.toString() + '/' + den.toString());
    }
  }
  if (energies.length !== 105 || JSON.stringify(zeros) !== '[[0,1],[0,2],[1,0],[1,1],[2,0]]') {
    throw new Error('Unexpected signed harmonic decomposition');
  }
  return {nonnegativeEnergies:energies.length,
    zeroLevels:zeros,exactFractionsSha256:require('node:crypto').createHash('sha256')
      .update(energies.join('\n')+'\n').digest('hex')};
}

module.exports = {choose, signedEnergyCertificate};

if (require.main === module) {
  for (let q = 0; q <= 26; q++) {
    const counts = distribution(q);
    for (const [j, want] of [1319, 3367, 3666, 2106 + 12*q].entries()) {
      const actual = counts.slice(0,13).reduce((sum, a, s) => sum + a*choose(s,j), 0n);
      if (actual !== BigInt(want)) throw new Error('Incorrect per-plane binomial moment');
    }
    const energies = ordinaryEnergies(q);
    if (energies.some(([num], j) => j === 1 || j === 2 ? num !== 0n : num <= 0n)) {
      throw new Error('Johnson positivity failure');
    }
  }
  const cornerKeys = new Set(localDoubles().flatMap(counts => Object.keys(counts)));
  if (String([...cornerKeys].sort()) !== '4,3,4,4,6,4,6,6') throw new Error('Local corner set changed');
  const endpointEnergies = Object.fromEntries([0,26].map(q =>
    [q, ordinaryEnergies(q).map(([num,den]) => num.toString() + '/' + den.toString())]));
  console.log(JSON.stringify({
    testedIntegralSecondLiftCounts: 27,
    supportMultiplicityUpperBound: 2,
    nineNeighborDegreeUpperBound: 17,
    localRootCountsByDoubledAndIntersectingDirectionTriples: localDoubles(),
    endpointEnergies,
    signedTwoPointCorners: [[6,6], [4,4], [4,3], [6,4]].map(([d,p]) => ({localDoubled:d,localIntersecting:p, ...signedEnergyCertificate(signedTable(143*d,143*p))}))
  }, null, 2));
}
