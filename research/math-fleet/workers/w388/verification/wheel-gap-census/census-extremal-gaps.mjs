import { pathToFileURL } from 'node:url';

// Exact CRT count of the extremal gaps in the 71# and 73# wheels.
// Run with Node 20 or newer: node census-extremal-gaps.mjs
// The optional --reverse-pair swaps primes 11 and 13 as an independent traversal.
const primesThrough73 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
  43, 47, 53, 59, 61, 67, 71, 73];

function bitCount32(value) {
  value -= (value >>> 1) & 0x55555555;
  value = (value & 0x33333333) + ((value >>> 2) & 0x33333333);
  return (((value + (value >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

// Our default input needs at most 51 bits after fixing the first two odd primes.
// Splitting into two words keeps each integer operation exact.
function bitCount(mask) {
  return bitCount32(Number(mask & 0xffffffffn)) + bitCount32(Number(mask >> 32n));
}

function countClass(q, halfWidth, requireRightUnit, class3, class5, swap) {
  const lastOffset = requireRightUnit ? halfWidth - 1 : halfWidth;
  const holes = [];
  for (let offset = 1; offset <= lastOffset; offset++) {
    if (offset % 3 !== class3 && offset % 5 !== class5) holes.push(offset);
  }
  if (holes.length > 64) throw Error('Two-word popcount capacity exceeded');
  const primes = primesThrough73.filter(p => p > 5 && p <= q);
  if (swap) [primes[1], primes[2]] = [primes[2], primes[1]];

  // Distinct residues sometimes cover the same subset of the surviving holes.
  // Retain their multiplicity, including all residues that cover nothing.
  const options = primes.map(p => {
    const multiplicities = new Map();
    for (let residue = 1; residue < p; residue++) {
      if (requireRightUnit && residue === halfWidth % p) continue;
      let mask = 0n;
      for (const [index, offset] of holes.entries()) {
        if (offset % p === residue) mask |= 1n << BigInt(index);
      }
      multiplicities.set(mask, (multiplicities.get(mask) ?? 0) + 1);
    }
    return [...multiplicities];
  });
  const memo = primes.map(() => new Map());
  let visited = 0;
  const zero = [0n, 0n, 0n];

  function count(index, uncovered) {
    const cache = memo[index];
    if (cache.has(uncovered)) return cache.get(uncovered);
    visited++;
    const size = bitCount(uncovered);
    let capacity = 0;
    for (let j = index; j < primes.length; j++) {
      let best = 0;
      for (const [mask] of options[j]) best = Math.max(best, bitCount(mask & uncovered));
      capacity += best;
    }
    if (capacity < size) {
      cache.set(uncovered, zero);
      return zero;
    }

    const counts = [0n, 0n, 0n];
    if (index === primes.length - 1) {
      // The final prime is q. Its one class hits at most two of these offsets.
      for (const [mask, multiplicity] of options[index]) {
        if ((uncovered & mask) === uncovered) counts[size] += BigInt(multiplicity);
      }
    } else {
      const transitions = new Map();
      for (const [mask, multiplicity] of options[index]) {
        const next = uncovered & ~mask;
        transitions.set(next, (transitions.get(next) ?? 0) + multiplicity);
      }
      for (const [next, multiplicity] of transitions) {
        const children = count(index + 1, next);
        for (let d = 0; d < counts.length; d++) {
          counts[d] += BigInt(multiplicity) * children[d];
        }
      }
    }
    cache.set(uncovered, counts);
    return counts;
  }

  const counts = count(0, (1n << BigInt(holes.length)) - 1n);
  return { class3, class5, holes: holes.length, states: visited, counts: counts.map(String) };
}

export function census(q, width, requireRightUnit, swap = false) {
  const half = width / 2;
  const cases = [];
  for (let class3 = 1; class3 < 3; class3++) {
    if (requireRightUnit && class3 === half % 3) continue;
    for (let class5 = 1; class5 < 5; class5++) {
      if (requireRightUnit && class5 === half % 5) continue;
      cases.push(countClass(q, half, requireRightUnit, class3, class5, swap));
    }
  }
  const total = [0n, 0n, 0n];
  for (const row of cases) {
    row.counts.forEach((number, d) => { total[d] += BigInt(number); });
  }
  return { q, width, rightUnit: requireRightUnit, cases, total: total.map(String) };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const swap = process.argv.includes('--reverse-pair');
  for (const [q, width, expected] of [[71, 174, '0,52,0'], [73, 190, '0,0,24']]) {
    for (const rightUnit of [true, false]) {
      const result = census(q, width, rightUnit, swap);
      if (result.total.join(',') !== (rightUnit ? expected : '0,0,0')) {
        throw Error('Unexpected CRT census: ' + JSON.stringify(result));
      }
      console.log(JSON.stringify(result));
    }
  }
}
