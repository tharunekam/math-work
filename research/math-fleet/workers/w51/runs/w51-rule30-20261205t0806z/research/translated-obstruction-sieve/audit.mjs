import assert from "node:assert/strict";
import { createHash } from "node:crypto";

function missing(period, m) {
  const h = period * m;
  const total = 2 ** h;
  const flags = new Uint8Array(total);
  const wordCount = 2 ** period;
  let physicalUpdates = 0;
  for (let base = 0; base < total; base += 32) {
    const initial = new Int32Array(h);
    for (let j = 0; j < h; j++) {
      for (let lane = 0; lane < 32; lane++) initial[j] |= (((base + lane) >>> j) & 1) << lane;
    }
    let bad = 0;
    for (let word = 1; word < wordCount; word++) {
      const cells = initial.slice();
      let live = -1;
      for (let t = 0; t < h && live !== 0; t++) {
        const b = (word >>> (t % period)) & 1;
        const next = (word >>> ((t + 1) % period)) & 1;
        if (b) live &= next ? ~cells[0] : cells[0];
        let east = -b;
        for (let j = 0; j < h - t - 1; j++) {
          const center = cells[j];
          cells[j] = cells[j + 1] ^ (center | east);
          east = center;
          physicalUpdates++;
        }
      }
      bad |= live;
    }
    for (let lane = 0; lane < 32 && base + lane < total; lane++) flags[base + lane] = (bad >>> lane) & 1;
  }
  return { flags, physicalUpdates };
}

function translated(prefix, a, n) {
  const period = prefix.length - 1;
  const residue = Number(a % BigInt(period));
  const complete = Math.floor(n / period);
  const end = residue + n % period;
  const wrap = end <= period ? prefix[end] - prefix[residue]
    : prefix[period] - prefix[residue] + prefix[end - period];
  return complete * prefix[period] + wrap;
}

function physical(seed, word, p, h) {
  let row = seed;
  for (let t = 0; t < h; t++) {
    const on = (word >>> (t % p)) & 1;
    const next = (word >>> ((t + 1) % p)) & 1;
    if (on && Number(row & 1n) === next) return true;
    row = (row >> 1n) ^ (row | ((row << 1n) | BigInt(on)));
  }
  return false;
}

function test(P, m, R) {
  const x = 2 ** m;
  const modulus = x ** P;
  assert(4 * P * P * R <= x);
  const sieves = Array.from({ length: P }, (_, i) => missing(i + 1, m));
  const sum = new Uint32Array(modulus + 1);
  const union = new Uint8Array(modulus);
  for (let r = 0; r < modulus; r++) {
    const bad = Number(sieves.some(s => s.flags[r % s.flags.length]));
    union[r] = bad;
    sum[r + 1] = sum[r] + bad;
  }
  const origins = [0n, 1n, BigInt(modulus - 1), BigInt(modulus + 37),
    (1n << 127n) + 977n, (1n << 511n) - 41n];
  const sizes = [modulus, modulus + 1, modulus + 97, 2 * modulus - 1, 19 * modulus + 17];
  const intervals = [];
  for (const a of origins) {
    for (const n of sizes) {
      const count = translated(sum, a, n);
      assert(R * count <= n);
      intervals.push({ startHex: a.toString(16), length: n, possible: count });
    }
  }

  let directSeeds = 0;
  for (const start of origins) {
    for (let i = 0; i < 137; i++) {
      const seed = start + BigInt(8191 * i);
      let bad = false;
      for (let p = 1; p <= P; p++) {
        for (let w = 1; w < 2 ** p; w++) if (!physical(seed, w, p, m * p)) bad = true;
      }
      assert.equal(bad, Boolean(union[Number(seed % BigInt(modulus))]));
      directSeeds++;
    }
  }
  return {
    maximumPeriod: P, rounds: m, denominator: R, modulus, finiteCandidates: sum[modulus],
    allResiduesSHA256: createHash("sha256").update(union).digest("hex"),
    packedPhysicalUpdates: sieves.reduce((n, s) => n + s.physicalUpdates, 0),
    directSeeds, intervals,
  };
}

const regimes = [[1, 3, 2], [2, 5, 2], [2, 6, 4], [3, 6, 1], [3, 7, 2]];
console.log(JSON.stringify(regimes.map(args => test(...args)), null, 2));
