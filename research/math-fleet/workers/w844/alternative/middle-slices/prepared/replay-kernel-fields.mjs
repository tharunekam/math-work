// Reproduce the prime-field population counts in the Lean certificates with BigInt.
import { readFileSync } from 'node:fs';
import { lowerBound, prepare } from '../replay.mjs';
import { complementPattern } from './check-patterns.mjs';

const levels = [
  [14, 4, 2, 15], [62, 6, 4, 63], [254, 8, 5, 255], [1022, 10, 7, 1023],
  [4094, 12, 9, 4095], [16382, 14, 11, 16383], [16384, 16, 10, 65535],
  [32768, 16, 11, 65535], [65534, 16, 12, 65535], [65536, 17, 12, 131071],
  [131072, 18, 13, 262143], [262144, 19, 14, 524287], [524286, 19, 15, 524287],
];

const fields = levels.map(([capacity, width, depth, modulus]) => {
  let mask = 1n;
  for (let level = 0; level < depth; ++level) {
    mask |= mask << BigInt(width * 2 ** level);
  }
  return { capacity, width, mask, modulus: BigInt(modulus) };
});

function rankChunk(mask, length) {
  if (length === 0) return 0;
  const field = fields.find(row => length <= row.capacity);
  if (!field) throw Error('Uncertified bit length ' + length);
  const prefix = mask & ((1n << BigInt(length)) - 1n);
  let sum = 0n;
  for (let shift = 0; shift < field.width; ++shift) {
    sum += (prefix >> BigInt(shift)) & field.mask;
  }
  return Number(sum % field.modulus);
}

function weighted(mask, size, offset, quotient, first, lower, upper, indices) {
  const begin = lowerBound(indices, lower);
  const stop = lowerBound(indices, upper);
  const weight = begin - lowerBound(indices, first);
  let previous = 0;
  let count = 0;
  let total = 0;
  for (let i = stop - 1; i >= begin; --i) {
    const next = Math.floor((Math.floor(quotient / indices[i]) + 1) / 2) - offset;
    if (next < previous || next > size) throw Error('Invalid rank interval');
    count += rankChunk(mask >> BigInt(previous), next - previous);
    total += count;
    previous = next;
  }
  if (weight) total += weight * (count + rankChunk(mask >> BigInt(previous), size - previous));
  return total;
}

function segment(data, patterns, offset, size) {
  let mask = (1n << BigInt(size)) - 1n;
  let value = 0;
  for (const { p, w, a, positive, negative } of data.primes) {
    if (Math.floor(w / (2 * offset + 1)) <= p) break;
    if (p >= 17) {
      const cut = t => Math.max(a, Math.min(data.y + 1, Math.floor(w / (2 * t + 1)) + 1));
      const lower = cut(offset + size);
      const upper = cut(offset);
      value += weighted(mask, size, offset, w, a, lower, upper, positive)
             - weighted(mask, size, offset, w, a, lower, upper, negative);
    }
    const key = size + '/' + p;
    if (!patterns.has(key)) patterns.set(key, complementPattern(size, p));
    mask &= patterns.get(key) >> BigInt((offset + (p + 1) / 2) % p);
  }
  return value;
}

function replayPrepared(endpoint, rows, first, after) {
  const data = prepare(endpoint);
  const patterns = new Map();
  const result = [];
  for (let row = first; row < after; ++row) {
    const { end, length, blocks, delta } = rows[row];
    let actual = 0;
    for (let n = 0; n < blocks; ++n) {
      actual += segment(data, patterns, end - (blocks - n) * length, length);
    }
    if (actual !== delta) throw Error('Mismatch at row ' + row + ': ' + actual);
    result.push({ row, actual });
  }
  return result;
}

const rows = JSON.parse(readFileSync(new URL('../checkpoints.json', import.meta.url), 'utf8'));
for (const endpoint of [3, 4]) {
  const start = performance.now();
  const verified = replayPrepared(endpoint, rows[endpoint], 0, rows[endpoint].length);
  const total = verified.reduce((sum, row) => sum + row.actual, 0);
  console.log(JSON.stringify({ endpoint, verified: verified.length, total,
    elapsed_seconds: (performance.now() - start) / 1000 }));
}
