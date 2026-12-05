#!/usr/bin/env node
'use strict';

// Every pure fiber has five red positions, no gap of seventeen blue cells,
// and no fully blue 17-term progression. The parent window supplies the holes.
const holes = new Set([0,1,2,17,18,19,34,35,36,102,103,104,119,120,121,136,137,138]);

function progression(length, start, difference) {
  return Array.from({ length }, (_, i) => start + difference * i);
}

function purePatterns(size, parity) {
  const blueRows = [];
  for (let difference = 1; 16 * difference < size; difference++) {
    for (let first = 0; first + 16 * difference < size; first++) {
      blueRows.push(progression(17, first, difference));
    }
  }

  const patterns = [];
  const chosen = [];
  function choose(start) {
    if (chosen.length === 5) {
      if (blueRows.every(row => chosen.some(x => row.includes(x)))) {
        patterns.push([...chosen]);
      }
      return;
    }
    const remaining = 4 - chosen.length;
    const first = Math.max(start, size - 17 * (remaining + 1));
    const last = Math.min(size - 1 - remaining, chosen.length ? chosen.at(-1) + 17 : 16);
    for (let i = first; i <= last; i++) {
      if (holes.has(2 * i + parity)) continue;
      chosen.push(i);
      choose(i + 1);
      chosen.pop();
    }
  }
  choose(0);
  return patterns;
}

function compatiblePairs(even, odd) {
  const oddColumn = Array(69).fill(0n);
  odd.forEach((pattern, index) => {
    pattern.forEach(x => { oddColumn[x] |= 1n << BigInt(index); });
  });

  const crossRows = [];
  for (let step = 1; 16 * step < 139; step += 2) {
    for (let start = 0; start + 16 * step < 139; start++) {
      const points = progression(17, start, step);
      const evenPart = points.filter(x => x % 2 === 0).map(x => x / 2);
      const oddPart = points.filter(x => x % 2 === 1);
      const possibleOdd = oddPart.reduce((mask, x) => mask | oddColumn[(x - 1) / 2], 0n);
      crossRows.push({ evenPart, possibleOdd });
    }
  }
  const fullMask = (1n << BigInt(odd.length)) - 1n;
  const pairs = [];
  even.forEach((pattern, evenId) => {
    let candidates = fullMask;
    for (const { evenPart, possibleOdd } of crossRows) {
      if (pattern.some(x => evenPart.includes(x))) continue;
      candidates &= possibleOdd;
      if (!candidates) break;
    }
    for (let word = 0; candidates; word++, candidates >>= 32n) {
      let bits = Number(candidates & 0xffffffffn);
      while (bits) {
        const index = 32 * word + 31 - Math.clz32(bits & -bits);
        pairs.push([evenId, index]);
        bits = (bits & (bits - 1)) >>> 0;
      }
    }
  });
  return pairs;
}

function doubleResidue(pattern) {
  const counts = [0,0,0,0];
  for (const site of pattern) counts[site % 4]++;
  const double = counts.indexOf(2);
  if (counts.filter(n => n === 1).length !== 3 || double < 0) throw Error('mod-eight profile');
  return double;
}

function countRowsEvenOdd() {
  return Array.from({ length: 4 }, () => Array(4).fill(0));
}

const even = purePatterns(70, 0);
const odd = purePatterns(69, 1);
const pairs = compatiblePairs(even, odd);
const allSteps = new Map();
const tightSteps = new Map();
const countsByResidue = countRowsEvenOdd();
const no34ByResidue = countRowsEvenOdd();
const tightExceptions = [];
for (const [left, right] of pairs) {
  const red = even[left].map(x => 2*x).concat(odd[right].map(x => 2*x+1)).sort((x,y) => x-y);
  const occupied = new Set(red);
  let differences = 0n;
  for (const x of red) {
    for (const y of red) {
      if (y > x && occupied.has(2*y-x)) differences |= 1n << BigInt(y-x);
    }
  }
  const e = doubleResidue(even[left]);
  const o = doubleResidue(odd[right]);
  countsByResidue[e][o]++;
  if (!(differences & (1n << 34n))) no34ByResidue[e][o]++;
  allSteps.set(differences, (allSteps.get(differences) || 0) + 1);
  const tight = [0,17,102,119].every(a => red.filter(x => a <= x && x < a+17).length === 1);
  if (tight) {
    tightSteps.set(differences,(tightSteps.get(differences)||0)+1);
    if (!(differences & (1n << 34n))) tightExceptions.push(red);
  }
}

function uncovered(histogram, differences) {
  const mask = differences.reduce((bits, d) => bits | (1n << BigInt(d)), 0n);
  let missing = 0;
  for (const [present, copies] of histogram) {
    if (!(present & mask)) missing += copies;
  }
  return missing;
}

function summary(histogram) {
  let minimumPairMiss = Infinity;
  for (let d = 1; d < 70; d++) {
    for (let e = 1; e < d; e++) minimumPairMiss = Math.min(minimumPairMiss, uncovered(histogram,[d,e]));
  }
  return {
    total: uncovered(histogram,[]), differenceProfiles: histogram.size,
    without17: uncovered(histogram,[17]), without34: uncovered(histogram,[34]),
    without17and13: uncovered(histogram,[17,13]),
    bestAnyTwo: minimumPairMiss,
    without11or13or17: uncovered(histogram,[11,13,17]),
    without22or26or34: uncovered(histogram,[22,26,34])
  };
}
const unrestricted = summary(allSteps);
const withEdgeBands = summary(tightSteps);
if (pairs.length !== 45876 || unrestricted.bestAnyTwo !== 10 || withEdgeBands.bestAnyTwo !== 8 ||
    tightExceptions.length !== 18 || unrestricted.without11or13or17 || withEdgeBands.without22or26or34) {
  throw Error('inconsistent progression catalogue');
}
console.log(JSON.stringify({ unrestricted, withEdgeBands, countsByResidue, no34ByResidue, tightExceptions }, null, 2));
