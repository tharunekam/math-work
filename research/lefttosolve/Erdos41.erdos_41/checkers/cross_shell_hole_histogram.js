"use strict";

// Replay the integer identities and the self-anchoring octave count used in
// FiniteHereditaryCrossShellHoles.md. All arithmetic here is exact within
// JavaScript's safe-integer range for the fixed deterministic inputs.
function generator(seed) {
  return () => {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return seed / 4294967296;
  };
}

function check(condition, reason) {
  if (!condition) throw Error(reason);
}

function isB3(sites) {
  const sums = new Set();
  for (let i = 0; i < sites.length; i++) {
    for (let j = 0; j <= i; j++) {
      for (let k = 0; k <= j; k++) {
        const sum = sites[i] + sites[j] + sites[k];
        if (sums.has(sum)) return false;
        sums.add(sum);
      }
    }
  }
  return true;
}

function checkHistograms(random) {
  let ledgers = 0, transfers = 0;
  for (let trial = 0; trial < 700; trial++) {
    const width = 1 << Math.floor(random() * 6);
    const parents = 1 + Math.floor(random() * 8);
    const rows = Array.from({length: parents}, () => {
      const level = Math.floor(1 + 50 * random());
      return Array.from({length: width}, () =>
        trial % 2 === 0 ? level + Math.floor(4 * random()) : Math.floor(30 * random()));
    });
    let coarse = 0, fine = 0, variance = 0;
    for (const row of rows) {
      const count = row.reduce((a, b) => a + b, 0);
      coarse += count * count;
      for (const value of row) {
        fine += value * value;
        variance += (width * value - count) ** 2;
      }
    }
    check(variance === width * (width * fine - coarse), "variance identity");
    for (let shift = 0; shift <= width; shift++) {
      let lag = 0;
      for (const row of rows) {
        for (let i = 0; i + shift < width; i++) lag += row[i] * row[i + shift];
      }
      check((width - shift) * coarse <= 2 * width ** 2 * lag + 2 * variance,
        "lag ledger");
      ledgers++;
      if (4 * shift <= width && 8 * (width * fine - coarse) <= coarse) {
        check(4 * width * lag >= coarse, "small energy increment transfer");
        transfers++;
      }
    }
  }
  return {ledgers, transfers};
}

function checkShells(random) {
  let rows = 0, diagonals = 0, labels = 0, holes = 0;
  for (let trial = 0; trial < 140; trial++) {
    const sites = [0];
    const pool = Array.from({length: 210}, () => 1 + Math.floor(random() * 18000));
    pool.sort((a, b) => a - b);
    for (const value of pool) {
      if (!sites.includes(value) && isB3([...sites, value])) sites.push(value);
      if (sites.length >= 24) break;
    }
    check(isB3(sites), "input B3 condition");
    rows++;
    const diagonalsSeen = new Map();
    for (let k = 0; k <= 15; k++) {
      const scale = 2 ** k;
      const old = sites.filter(x => x <= scale);
      const anchors = old.filter(x => 2 * x <= scale);
      const shell = sites.filter(x => scale < x && x <= 2 * scale);
      const oldFourDifferences = new Set();
      for (const a of old) for (const b of old) {
        for (const c of old) for (const d of old) oldFourDifferences.add(a + b - c - d);
      }
      for (const y of shell) for (const z of shell) if (y > z) {
        check(!oldFourDifferences.has(y - z), "gap belongs to old four-sum spectrum");
        holes++;
      }
      for (let j = 1; j <= Math.min(k, 10); j++) {
        const ell = k - j, radius = 2 ** ell;
        if (!diagonalsSeen.has(ell)) diagonalsSeen.set(ell, new Set());
        const seen = diagonalsSeen.get(ell);
        for (const x of anchors) for (const y of shell) for (const z of shell) {
          const value = x + y - z;
          if (y === z || Math.abs(value) > 2 * radius) continue;
          check(!seen.has(value), "repeated mixed signed label");
          seen.add(value);
          labels++;
        }
      }
    }
    for (const [ell, seen] of diagonalsSeen) {
      check(seen.size <= 4 * 2 ** ell + 1, "signed diagonal capacity");
      diagonals++;
    }
  }
  return {rows, diagonals, labels, holes};
}

function checkOctaves() {
  let octaveTests = 0;
  for (let length = 1; length <= 12; length++) {
    for (let mask = 0; mask < (1 << length); mask++) {
      const counts = [0];
      for (let k = 0; k < length; k++) counts.push(counts[k] + ((mask >> k) & 1));
      for (let lag = 1; lag <= 8; lag++) for (let window = 1; window <= 10; window++) {
        let failures = 0;
        for (let k = 0; k < length; k++) {
          if (counts[k + 1] === counts[k]) continue;
          const end = Math.max(0, k - lag + 1);
          if (counts[end] === counts[Math.max(0, end - window)]) failures++;
        }
        check(failures <= lag * (1 + Math.floor(length / window)), "preceding empty gap bound");
        octaveTests++;
      }
    }
  }
  return {octaveTests};
}

function replay() {
  const random = generator(410487);
  return {...checkHistograms(random), ...checkShells(random), ...checkOctaves()};
}

if (require.main === module) {
  const actual = replay();
  const expected = {ledgers:7971, transfers:1343, rows:140, diagonals:2100,
    labels:73241, holes:2152, octaveTests:655200};
  check(JSON.stringify(actual) === JSON.stringify(expected), "replay counts changed");
  console.log(JSON.stringify(actual));
}
