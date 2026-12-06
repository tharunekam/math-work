// Profile every requested leaf prefix in the two original A247824 middle sweeps.
import { readFileSync } from 'node:fs';

function lowerBound(values, target) {
  let lo = 0;
  let hi = values.length;
  while (lo < hi) {
    const mid = (lo + hi) >> 1;
    if (values[mid] < target) lo = mid + 1;
    else hi = mid;
  }
  return lo;
}

function primeRows(x, y, cutoff) {
  const least = new Uint16Array(y + 1);
  const mu = new Int8Array(y + 1);
  mu[1] = 1;
  for (let p = 2; p <= y; ++p) {
    if (least[p] !== 0) continue;
    for (let n = p; n <= y; n += p) {
      if (least[n] === 0) least[n] = p;
    }
  }
  for (let n = 2; n <= y; ++n) {
    const prime = least[n];
    const quotient = n / prime;
    mu[n] = quotient % prime === 0 ? 0 : -mu[quotient];
  }
  const rows = [];
  for (let r = 17; r < cutoff; ++r) {
    if (least[r] !== r) continue;
    const indicesBySign = [[], []];
    for (let n = 2; n <= y; ++n) {
      if (least[n] > r && mu[n] !== 0)
        indicesBySign[mu[n] === 1 ? 0 : 1].push(n);
    }
    rows.push({ r, w: Math.floor(x / r), a: Math.floor(y / r) + 1, indicesBySign });
  }
  return rows;
}

function profile(endpoint, checkpoints) {
  const [x, y, cutoff] = endpoint === 3
    ? [11092009835083, 22301, 1825] : [30110134441897, 31110, 2343];
  const primes = primeRows(x, y, cutoff);
  const results = {
    endpoint, blocks: 0, number_of_prime_steps: 0, positive_and_negative_pieces: 0,
    full_count_queries: 0, partial_count_queries: 0, old_prefix_bits: 0,
    old_bits_after_guarding_zero_weight: 0, monotone_slice_bits: 0,
    strict_partial_prefix_jumps: 0, unordered_fallbacks: 0, largest_partial_list: 0,
  };
  let firstOffset = 0;
  for (const { end, length, blocks } of checkpoints) {
    for (let block = 0; block < blocks; ++block) {
      const offset = firstOffset + block * length;
      ++results.blocks;
      for (const { r, w, a, indicesBySign } of primes) {
        if (Math.floor(w / (2 * offset + 1)) <= r) break;
        ++results.number_of_prime_steps;
        const cut = t => Math.max(a, Math.min(y + 1, Math.floor(w / (2 * t + 1)) + 1));
        const lower = cut(offset + length);
        const upper = cut(offset);
        for (const values of indicesBySign) {
          ++results.positive_and_negative_pieces;
          const begin = lowerBound(values, lower);
          const stop = lowerBound(values, upper);
          const full = begin > lowerBound(values, a);
          results.old_prefix_bits += length;
          if (full) {
            ++results.full_count_queries;
            results.old_bits_after_guarding_zero_weight += length;
          }
          results.largest_partial_list = Math.max(results.largest_partial_list, stop - begin);
          let previous = 0;
          for (let j = stop - 1; j >= begin; --j) {
            const next = Math.floor((Math.floor(w / values[j]) + 1) / 2) - offset;
            if (next < 0 || next > length) throw Error('unclipped partial interval');
            if (next < previous) ++results.unordered_fallbacks;
            if (next > previous) ++results.strict_partial_prefix_jumps;
            results.old_prefix_bits += next;
            results.old_bits_after_guarding_zero_weight += next;
            results.monotone_slice_bits += next >= previous ? next - previous : next;
            previous = next;
            ++results.partial_count_queries;
          }
          if (full) results.monotone_slice_bits += length - previous;
        }
      }
    }
    if (firstOffset + length * blocks !== end) throw Error('noncontiguous checkpoints');
    firstOffset = end;
  }
  return results;
}

const schedules = JSON.parse(readFileSync(new URL('./checkpoints.json', import.meta.url), 'utf8'));
console.log(JSON.stringify([3, 4].map(endpoint => profile(endpoint, schedules[endpoint])), null, 2));
