'use strict';

// Run with node half_density_copy_rigidity.js.
function check(ok, message) {
  if (!ok) throw Error(message);
}
function parity(x) {
  let s = 0;
  for (; x; x &= x - 1) s ^= 1;
  return s;
}
function testRules(k) {
  const n = 2 ** k;
  const full = 2 ** n - 1;
  const rules = [];
  const positive = new Set();
  const odd = new Set();
  for (let s = 1; s < n; s++) {
    let mask = 0;
    for (let x = 0; x < n; x++) mask += parity(s & x) * 2 ** x;
    positive.add(mask);
    if (parity(s)) {
      odd.add(mask);
      odd.add(full ^ mask);
    }
  }
  for (let mask = 0; mask <= full; mask++) {
    const bits = Array.from({length: n}, (_, x) => (mask >> x) & 1);
    const w = Array.from({length: n}, (_, s) =>
      bits.reduce((sum, bit, x) => sum + (parity(s & x) ? -bit : bit), 0));
    rules.push({bits, w});
  }
  const result = {k, orderedRulePairs: rules.length ** 2, parallelEquality: 0,
                  adjacentEquality: 0, oddEquality: 0};
  for (let i = 0; i < rules.length; i++) for (let j = 0; j < rules.length; j++) {
    const a = rules[i], b = rules[j];
    let pm = 0, am = 0, om = 0, cluster = 0, absDef = 0;
    let parallelFourier = 0, oddFourier = 0;
    const overlap = a.bits.reduce((sum, bit, x) => sum + bit * b.bits[x], 0);
    for (let s = 0; s < n; s++) {
      const sq = a.w[s] ** 2 + b.w[s] ** 2;
      parallelFourier += (a.w[s] + b.w[s]) * sq;
      oddFourier += (parity(s) ? -1 : 1) * sq ** 2;
    }
    for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) {
      const z = x ^ y, c = a.bits[x] + b.bits[x];
      const xy = a.bits[x]*a.bits[y] + b.bits[x]*b.bits[y];
      const xz = a.bits[x]*a.bits[z] + b.bits[x]*b.bits[z];
      const yz = a.bits[y]*a.bits[z] + b.bits[y]*b.bits[z];
      pm += c * yz;
      am += xy * xz;
      cluster += xy * (c - xy);
      absDef += Math.max(0, xy + xz - c);
      for (let t = 0; t < n; t++) {
        const fourth = (n-1) ^ x ^ y ^ t;
        om += xy * (a.bits[t]*a.bits[fourth] + b.bits[t]*b.bits[fourth]);
      }
    }
    check(parallelFourier === n * pm, 'parallel xor transform');
    check(oddFourier === n * om, 'odd four-column transform');
    check(absDef ** 2 <= n ** 2 * am, 'adjacent product bound');
    check(cluster === overlap*(a.w[0]+b.w[0]-2*overlap), 'cluster variance');
    if (a.w[0] + b.w[0] < n) continue;
    if (pm === 0) {
      check(a.w[0]+b.w[0] === n && i === j && positive.has(i), 'parallel equality');
      result.parallelEquality++;
    }
    if (am === 0) {
      check(a.w[0]+b.w[0] === n && i === j && positive.has(i), 'adjacent equality');
      result.adjacentEquality++;
    }
    if (om === 0) {
      check(a.w[0]+b.w[0] === n && odd.has(i) && (i === j || i === (full^j)),
        'odd equality has a common unsigned odd support');
      result.oddEquality++;
    }
  }
  return result;
}
function testPhysical(cases) {
  const result = [];
  for (const [name, extra] of cases) {
    const columns = [0,7,11,13,14,...extra];
    let counts = Array(16).fill(0);
    counts[0] = 1;
    const rows = [];
    for (let d = 1; d <= 10; d++) {
      const next = Array(16).fill(0);
      for (const s of columns) for (let j = 0; j < 16; j++) next[j^s] += counts[j];
      counts = next;
      check(counts.reduce((x,y)=>x+y,0) === columns.length**d, 'xor total');
      if (d === 1) check(!counts[15] && counts[0], 'positive projection only');
      if (d >= 2) check(counts[0] && counts[15], 'same-sign obstruction');
      if (d >= 4) check(Math.min(...counts) >= columns.length**(d-4), 'four-column floor');
      rows.push([counts[0], counts[15], Math.min(...counts)]);
    }
    result.push({name, columns, countsAtZeroFullAndSmallest: rows});
  }
  return result;
}
const receipt = {
  uniformRuleTests: [1,2,3].map(testRules),
  physicalConvolutions: testPhysical([
    ['single-edge',[1,2,4,8]], ['parallel-two',[3,12]],
    ['adjacent-two',[5,6,9,10]]
  ])
};
console.log(JSON.stringify(receipt,null,2));
