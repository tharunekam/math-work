import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

function primeDivisors(integer) {
  const factors = [];
  let remaining = integer;
  for (let d = 2; d * d <= remaining; d++) {
    if (remaining % d !== 0) continue;
    factors.push(d);
    while (remaining % d === 0) remaining /= d;
  }
  if (remaining > 1) factors.push(remaining);
  return factors;
}

function residue(value, prime) {
  return ((value % prime) + prime) % prime;
}

function coveringWitness(points, endpoints, oldPrimes, budget) {
  const candidatePrimes = new Set();
  for (let i = 0; i < points.length; i++) {
    for (let j = 0; j < i; j++) {
      for (const prime of primeDivisors(Math.abs(points[i] - points[j]))) {
        if (!oldPrimes.has(prime)) candidatePrimes.add(prime);
      }
    }
  }
  const options = [];
  for (const prime of candidatePrimes) {
    const classes = new Map();
    for (let i = 0; i < points.length; i++) {
      const r = residue(points[i], prime);
      if (endpoints.some(v => residue(v, prime) === r)) continue;
      classes.set(r, (classes.get(r) ?? 0n) | (1n << BigInt(i)));
    }
    options.push([prime, [...classes].filter(([, mask]) => (mask & (mask - 1n)) !== 0n)]);
  }

  function search(uncovered, firstPrime, available, chosen) {
    const singletons = points.filter((v, i) => (uncovered & (1n << BigInt(i))) !== 0n);
    if (singletons.length <= available) return {classes: chosen, singletons};
    if (!available) return null;
    for (let i = firstPrime; i < options.length; i++) {
      const [prime, classes] = options[i];
      for (const [r, mask] of classes) {
        const hits = uncovered & mask;
        if ((hits & (hits - 1n)) === 0n) continue;
        const result = search(uncovered & ~mask, i + 1, available - 1, [...chosen, [prime, r]]);
        if (result) return result;
      }
    }
    return null;
  }
  return search((1n << BigInt(points.length)) - 1n, 0, budget, []);
}

function analyze(rows, gap, budget) {
  const oldPrimes = new Set(rows.map(([prime]) => prime));
  const isUnit = position => rows.every(([prime, start]) => (start + position) % prime !== 0);
  function stoppingPrefix(begin, direction) {
    const prefix = [];
    for (let position = begin; ; position += direction) {
      if (!isUnit(position)) continue;
      prefix.push(position);
      if (!coveringWitness(prefix, [], oldPrimes, budget)) return prefix;
    }
  }
  const left_stop = stoppingPrefix(0, -1);
  const right_stop = stoppingPrefix(gap, 1);
  let width = 0, windows = [];
  for (let i = 0; i < left_stop.length; i++) {
    for (let j = 0; j < right_stop.length; j++) {
      const ends = [left_stop[i], right_stop[j]];
      const distance = ends[1] - ends[0];
      if (distance < width) continue;
      const erased = [...left_stop.slice(0, i), ...right_stop.slice(0, j)];
      const witness = coveringWitness(erased, ends, oldPrimes, budget);
      if (!witness) continue;
      if (distance > width) windows = [];
      width = distance;
      windows.push({ends, ...witness});
    }
  }
  return {width, windows, left_stop, right_stop};
}

const certificate = JSON.parse(readFileSync(new URL('./maximal-gap-small-extensions.json', import.meta.url), 'utf8'));
for (const [rank, packet] of Object.entries(certificate.ranks)) {
  for (const [i, rows] of packet.orientations.entries()) {
    assert.equal(rows.length, Number(rank));
    const primes = new Set(rows.map(([p]) => p));
    assert.equal(primes.size, rows.length);
    for (const [p, r] of rows) {
      assert(r >= 0 && r < p);
      for (let d = 2; d*d <= p; d++) assert.notEqual(p % d, 0);
    }
    const old = [];
    for (let h = 0; h <= packet.originalWidth; h++) if (rows.every(([p,r]) => (r+h)%p !== 0)) old.push(h);
    assert.deepEqual(old, [0,packet.originalWidth]);
    for (let s = 1; s <= 44 - Number(rank); s++) {
      const actual = {rank:Number(rank), i, s, ...analyze(rows, packet.originalWidth, s)};
      assert.deepEqual(actual, certificate.results.find(r => r.rank === actual.rank && r.i === i && r.s === s));
    }
  }
}
assert.equal(certificate.results.length, 22);
console.log(JSON.stringify(certificate.results.map(r => [r.rank,r.i,r.s,r.width])));
