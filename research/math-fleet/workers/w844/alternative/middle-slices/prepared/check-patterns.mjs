// Compare the Lean prime-pattern construction to ordinary marking of odd multiples.
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

function oddPrimesBefore(limit) {
  const composite = new Uint8Array(limit);
  const primes = [];
  for (let p = 2; p < limit; ++p) {
    if (composite[p]) continue;
    if (p > 2) primes.push(p);
    for (let k = p * p; k < limit; k += p) composite[k] = 1;
  }
  return primes;
}

function complementPattern(width, prime) {
  const depth = Math.floor(Math.log2(Math.floor((width + prime) / prime))) + 1;
  let periodic = 1n;
  for (let level = 0; level < depth; ++level) {
    periodic |= periodic << BigInt(prime * 2 ** level);
  }
  return periodic ^ ((1n << BigInt(width + prime)) - 1n);
}

function popcount(word) {
  word -= (word >>> 1) & 0x55555555;
  word = (word & 0x33333333) + ((word >>> 2) & 0x33333333);
  return Math.imul((word + (word >>> 4)) & 0x0f0f0f0f, 0x01010101) >>> 24;
}

function checkSegment(x, primes, table, row, offset, size) {
  let mask = (1n << BigInt(size)) - 1n;
  const words = new Uint32Array(Math.ceil(size / 32)).fill(0xffffffff);
  const excess = (32 - size % 32) % 32;
  words[words.length - 1] >>>= excess;
  let used = 0;
  for (const p of primes) {
    if (Math.floor(Math.floor(x / p) / (2 * offset + 1)) <= p) break;
    const key = size + '/' + p;
    if (!table.has(key)) table.set(key, complementPattern(size, p));
    const phase = (offset + (p + 1) / 2) % p;
    mask &= table.get(key) >> BigInt(phase);
    const first = ((p - (2 * offset + 1) % p) * ((p + 1) / 2)) % p;
    for (let j = first; j < size; j += p) words[j >>> 5] &= ~(1 << (j & 31));
    ++used;
  }
  const hex = mask.toString(16).padStart(words.length * 8, '0');
  let retained = 0;
  for (let j = 0; j < words.length; ++j) {
    const start = hex.length - 8 * (j + 1);
    if (parseInt(hex.slice(start, start + 8), 16) !== words[j]) {
      throw Error('Sieve mismatch at row ' + row + ', offset ' + offset + ', word ' + j);
    }
    retained += popcount(words[j]);
  }
  return { row, offset, size, prime_rows: used, retained_bits: retained };
}

function checkEndpoint(endpoint, rows) {
  const [x, bound] = endpoint === 3 ? [11092009835083, 1825] : [30110134441897, 2343];
  const primes = oddPrimesBefore(bound);
  const table = new Map();
  const segments = [];
  const sample = [0, Math.floor(rows.length / 4), Math.floor(rows.length / 2),
    Math.floor(3 * rows.length / 4), rows.length - 1];
  for (const row of sample) {
    const { end, length: size, blocks } = rows[row];
    for (const k of new Set([0, Math.floor(blocks / 2), blocks - 1])) {
      const offset = end - size * (blocks - k);
      segments.push(checkSegment(x, primes, table, row, offset, size));
    }
  }
  return { endpoint, checked_segments: segments.length,
    checked_bit_positions: segments.reduce((sum, s) => sum + s.size, 0),
    prime_rows: segments.reduce((sum, s) => sum + s.prime_rows, 0),
    retained_bits: segments.reduce((sum, s) => sum + s.retained_bits, 0),
    distinct_patterns: table.size, segments };
}

export { complementPattern };

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const checkpoints = JSON.parse(readFileSync(new URL('../checkpoints.json', import.meta.url), 'utf8'));
  console.log(JSON.stringify([3, 4].map(endpoint => checkEndpoint(endpoint, checkpoints[endpoint])), null, 2));
}
