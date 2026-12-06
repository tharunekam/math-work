import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

// Replay W844's signed special-leaf increments from fresh odd-prime sieve words.
function lowerBound(items, target) {
  let lo = 0;
  let hi = items.length;
  while (lo < hi) {
    const mid = (lo + hi) >>> 1;
    if (items[mid] < target) lo = mid + 1;
    else hi = mid;
  }
  return lo;
}

function popcount(word) {
  word -= (word >>> 1) & 0x55555555;
  word = (word & 0x33333333) + ((word >>> 2) & 0x33333333);
  return Math.imul((word + (word >>> 4)) & 0x0f0f0f0f, 0x01010101) >>> 24;
}

function rankSlice(words, lo, hi) {
  if (lo === hi) return 0;
  if (lo > hi) throw Error('prefix requests are out of order');
  const first = lo >>> 5;
  const last = (hi - 1) >>> 5;
  const left = 0xffffffff << (lo & 31);
  const right = 0xffffffff >>> ((32 - (hi & 31)) & 31);
  if (first === last) return popcount(words[first] & left & right);
  let count = popcount(words[first] & left) + popcount(words[last] & right);
  for (let i = first + 1; i < last; ++i) count += popcount(words[i]);
  return count;
}

function prepare(endpoint) {
  const [x, y, bound] = endpoint === 3 ? [11092009835083, 22301, 1825]
    : [30110134441897, 31110, 2343];
  const least = new Uint16Array(y + 1);
  const mu = new Int8Array(y + 1);
  mu[1] = 1;
  for (let p = 2; p <= y; ++p) {
    if (least[p]) continue;
    for (let n = p; n <= y; n += p) {
      if (!least[n]) least[n] = p;
    }
  }
  for (let n = 2; n <= y; ++n) {
    const p = least[n];
    const q = n / p;
    mu[n] = q % p === 0 ? 0 : -mu[q];
  }
  const primes = [];
  for (let p = 3; p < bound; ++p) {
    if (least[p] !== p) continue;
    const positive = [];
    const negative = [];
    if (p >= 17) {
      for (let n = 2; n <= y; ++n) {
        if (least[n] <= p || mu[n] === 0) continue;
        (mu[n] === 1 ? positive : negative).push(n);
      }
    }
    primes.push({ p, w: Math.floor(x / p), a: Math.floor(y / p) + 1,
                  positive, negative });
  }
  return { x, y, primes };
}

function weighted(words, size, offset, w, a, u, v, indices) {
  const first = lowerBound(indices, u);
  const stop = lowerBound(indices, v);
  const whole = first - lowerBound(indices, a);
  let previous = 0;
  let rank = 0;
  let total = 0;
  for (let j = stop - 1; j >= first; --j) {
    const next = Math.floor((Math.floor(w / indices[j]) + 1) / 2) - offset;
    if (next < previous || next > size) throw Error('unexpected clipped prefix');
    rank += rankSlice(words, previous, next);
    total += rank;
    previous = next;
  }
  if (whole) total += whole * (rank + rankSlice(words, previous, size));
  return total;
}

function blockValue(prepared, offset, size) {
  const words = new Uint32Array(Math.ceil(size / 32)).fill(0xffffffff);
  const excess = (32 - size % 32) % 32;
  words[words.length - 1] >>>= excess;
  let signed = 0;
  const firstOdd = 2 * offset + 1;
  for (const prime of prepared.primes) {
    const { p, w, a, positive, negative } = prime;
    if (Math.floor(w / firstOdd) <= p) break;
    if (p >= 17) {
      const cut = t => Math.max(a, Math.min(prepared.y + 1, Math.floor(w / (2 * t + 1)) + 1));
      const u = cut(offset + size);
      const v = cut(offset);
      signed += weighted(words, size, offset, w, a, u, v, positive)
        - weighted(words, size, offset, w, a, u, v, negative);
    }
    const first = ((p - firstOdd % p) * ((p + 1) / 2)) % p;
    for (let j = first; j < size; j += p) words[j >>> 5] &= ~(1 << (j & 31));
  }
  if (!Number.isSafeInteger(signed)) throw Error('nonintegral or oversized result');
  return signed;
}

function replay(endpoint, rows, first, after) {
  const prepared = prepare(endpoint);
  const result = [];
  for (let row = first; row < after; ++row) {
    const { end, length, blocks, delta } = rows[row];
    const start = end - length * blocks;
    let actual = 0;
    for (let i = 0; i < blocks; ++i) actual += blockValue(prepared, start + i * length, length);
    if (actual !== delta) throw Error('row ' + row + ': ' + actual + ' differs from ' + delta);
    result.push({ row, start, end, blocks, stride: length, actual_delta: actual });
  }
  return result;
}

export { lowerBound, prepare, rankSlice, weighted };

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const arrays = JSON.parse(readFileSync(new URL('./checkpoints.json', import.meta.url), 'utf8'));
  for (const endpoint of [3, 4]) {
    const start = performance.now();
    const original = arrays[endpoint];
    const values = replay(endpoint, original, 0, original.length);
    const total = values.reduce((sum, row) => sum + row.actual_delta, 0);
    console.log(JSON.stringify({ endpoint, rows: values.length, total,
      elapsed_seconds: (performance.now() - start) / 1000 }));
  }
}
