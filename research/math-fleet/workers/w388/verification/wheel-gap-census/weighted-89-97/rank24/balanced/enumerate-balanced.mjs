// Exact enumeration of rank-24 balanced half-interval covers containing the
// 21 mandatory primes in Hajdu--Saradha, Theorem 1.3 (forward implication).
const mandatoryOdd = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 73, 89, 101];
const extras = [67, 71, 79, 83, 97, 103, 107, 109, 113];
const width = 117;
const bit = n => 1n << BigInt(n - 1);
const universe = (1n << BigInt(width)) - 1n;
function pop(bits) {
  let count = 0;
  while (bits !== 0n) {
    bits &= bits - 1n;
    count++;
  }
  return count;
}
function residueMasks(p) {
  return Array.from({length: p}, (_, residue) => {
    let mask = 0n;
    for (let n = residue || p; n <= width; n += p) mask |= bit(n);
    return {residue, mask};
  });
}
const masks = new Map([...mandatoryOdd, ...extras].map(p => [p, residueMasks(p)]));
function enumerate(extra) {
  const primes = [...mandatoryOdd, ...extra].sort((a, b) => a - b);
  const high = primes.filter(p => p > 89);
  const low = primes.filter(p => p <= 89);
  const found = new Map();
  const counters = {largeAssignments: 0, smallRoots: 0, searchNodes: 0, terminalTests: 0};
  function save(pairs) {
    const ordered = pairs.slice().sort((a, b) => a[0] - b[0]);
    if (ordered.length !== 23 || new Set(ordered.map(x => x[0])).size !== 23)
      throw Error('row count');
    const privateCounts = new Map(primes.map(p => [p, 0]));
    for (let n = 1; n <= width; n++) {
      const hits = ordered.filter(([p, r]) => n % p === r);
      if (!hits.length) throw Error('uncovered position');
      if (hits.length === 1) privateCounts.set(hits[0][0], privateCounts.get(hits[0][0]) + 1);
    }
    if (primes.some(p => privateCounts.get(p) < (p > 89 ? 2 : 1)))
      throw Error('nonexclusive solution');
    const key = JSON.stringify(ordered);
    if (found.has(key)) throw Error('nondisjoint enumeration');
    found.set(key, ordered);
  }
  function terminal(pairs, sites, pending) {
    counters.terminalTests++;
    const choices = pending.map(({p, classes}) => ({
      p,
      candidates: classes.filter(c => pop(c.mask & sites) === 1)
    })).sort((a, b) => a.candidates.length - b.candidates.length);
    function match(i, taken, assignments) {
      if (i === choices.length) {
        if (taken !== sites) throw Error('incomplete terminal matching');
        save(pairs.concat(assignments));
        return;
      }
      const {p, candidates} = choices[i];
      for (const c of candidates) {
        const site = c.mask & sites;
        if ((taken & site) === 0n)
          match(i + 1, taken | site, assignments.concat([[p, c.residue]]));
      }
    }
    match(0, 0n, []);
  }
  function search(pairs, sites, active, deferred) {
    counters.searchNodes++;
    const excess = pop(sites) - active.length - deferred.length;
    if (excess < 0) return;
    if (excess === 0) {
      terminal(pairs, sites, active.concat(deferred));
      return;
    }
    const candidates = [];
    const singles = deferred.slice();
    let surplus = 0, best, bestScore = -1;
    for (const row of active) {
      const multi = [], single = [];
      for (const c of row.classes) {
        const n = pop(c.mask & sites);
        if (n >= 2) multi.push({...c, n});
        else if (n === 1) single.push(c);
      }
      if (!multi.length) {
        if (!single.length) return;
        singles.push({p: row.p, classes: single});
        continue;
      }
      multi.sort((a, b) => b.n - a.n || a.residue - b.residue);
      const gain = multi[0].n - 1;
      surplus += gain;
      const item = {row, multi, single, gain};
      candidates.push(item);
      const score = gain * gain / multi.length;
      if (score > bestScore) { bestScore = score; best = item; }
    }
    if (surplus < excess) return;
    const other = candidates.filter(c => c !== best).map(c => c.row);
    for (const c of best.multi) {
      if (surplus - best.gain + c.n - 1 < excess) break;
      search(pairs.concat([[best.row.p, c.residue]]), sites & ~c.mask, other, singles);
    }
    if (best.single.length && surplus - best.gain >= excess)
      search(pairs, sites, other, singles.concat([{p: best.row.p, classes: best.single}]));
  }
  function large(i, privateSites, pairs) {
    if (i < high.length) {
      const p = high[i];
      for (let r = 1; r <= width - p; r++) {
        const mask = masks.get(p)[r].mask;
        if ((mask & privateSites) === 0n)
          large(i + 1, mask | privateSites, pairs.concat([[p, r]]));
      }
      return;
    }
    counters.largeAssignments++;
    const allowed = low.map(p => ({
      p, classes: masks.get(p).filter(c => (c.mask & privateSites) === 0n)
    }));
    if (allowed.some(row => !row.classes.length)) return;
    function small(j, sites, fixed) {
      if (j === 3) {
        counters.smallRoots++;
        search(fixed, sites, allowed.slice(3), []);
        return;
      }
      const {p, classes} = allowed[j];
      for (const c of classes) small(j + 1, sites & ~c.mask, fixed.concat([[p, c.residue]]));
    }
    small(0, universe & ~privateSites, pairs);
  }
  large(0, 0n, []);
  return {extra, ...counters, covers: Array.from(found.values())};
}

const records = [];
for (let i = 0; i < extras.length; i++)
  for (let j = i + 1; j < extras.length; j++)
    for (let k = j + 1; k < extras.length; k++)
      records.push(enumerate([extras[i], extras[j], extras[k]]));
const actual = records.flatMap(r => r.covers).map(v => JSON.stringify(v)).sort();
const wanted = Array.from({length: 2}, (_, reflection) => {
  const base = [[3,2],[5,4],[7,3],[11,4],[13,7],[17,8],[19,2],[23,13],[29,3],[31,26],[37,30],[41,22],[43,12],[47,6],[53,43],[59,16],[61,51],[73,18],[79,27],[89,28],[101,1]];
  const out = [];
  for (const p of [67,71,83]) for (const q of [67,71,83]) {
    if (p === q) continue;
    const pair = base.concat([[p,58], [q,60]]).map(([l,r]) =>
      [l, reflection ? (118-r)%l : r]).sort((a,b) => a[0]-b[0]);
    out.push(JSON.stringify(pair));
  }
  return out;
}).flat().sort();
if (records.length !== 84 || JSON.stringify(actual) !== JSON.stringify(wanted))
  throw Error('Discovery disagrees with the twelve published and independently reconstructed profiles');
console.log(JSON.stringify(records, null, 2));
