/** Bound the first 45 sites using the actual 45-site word at the right.
 * The last three sites of a progression can eliminate only the final 22
 * sites of the left half. Earlier left sites remain available at the root.
 */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {physicalWords} from '../census/physical_words.mjs';
import {exactCap23} from './raw_split.mjs';

const shifts = Array.from({length: 22}, (_, i) => {
  const d = i + 1;
  return [2**d, 2**(2*d), 2**d - 1, 22 - d];
});

export function allowedSuffix(word) {
  let blocked = 0;
  for (const [first, second, low, offset] of shifts) {
    const three = (word | 0) & (Math.floor(word / first) | 0) &
      (Math.floor(word / second) | 0) & low;
    blocked |= three << offset;
  }
  return (2**22 - 1) ^ blocked;
}

export function rootScores(population, capacity, visit = () => {}) {
  const cache = new Int16Array(2**22);
  const hist12 = {}, hist16 = {}, hist23 = {}, histParity = {};
  let words = 0, unique = 0, pass12 = 0, pass23 = 0, passParity = 0;
  const record = (hist, score) => { hist[score] = (hist[score] ?? 0) + 1; };
  physicalWords(population, word => {
    words++;
    const suffix = allowedSuffix(word);
    const left = 2**23 - 1 + 2**23 * suffix;
    let s12, s16;
    if (cache[suffix]) {
      s12 = cache[suffix] & 31;
      s16 = cache[suffix] >> 5;
    } else {
      unique++;
      s12 = capacity[left % 4096] + capacity[Math.floor(left / 4096) % 4096] +
        capacity[Math.floor(left / 2**24) % 4096] + capacity[Math.floor(left / 2**36)];
      s16 = capacity[left % 65536] + capacity[Math.floor(left / 65536) % 65536] +
        capacity[Math.floor(left / 2**32)];
      cache[suffix] = s12 + 32 * s16;
    }
    const firstRight = word % 2;
    const anchored = firstRight * 2**22;
    const split22 = capacity[2**22 - 1] + capacity[2 * suffix + 1];
    const split23 = capacity[2**23 - 1] + capacity[suffix + anchored] - firstRight;
    const contiguous = Math.min(split22, split23);
    let even = 4095, odd = 2047;
    for (let j = 0; j < 22; j++) {
      if (!(suffix & (1 << j))) continue;
      const p = 23 + j;
      if (p % 2) odd |= 1 << ((p - 1) / 2);
      else even |= 1 << (p / 2);
    }
    const parity = Math.min(contiguous, capacity[even] + capacity[odd + anchored] - firstRight);
    record(hist12,s12); record(hist16,s16); record(hist23,contiguous); record(histParity,parity);
    if (s12 + population <= 40) { pass12++; visit(word,s12); }
    if (contiguous + population <= 40) pass23++;
    if (parity + population <= 40) passParity++;
  });
  return {k: population, words, distinct_allowed_suffixes: unique, pass12, pass23, passParity,
          hist12, hist16, hist23, histParity};
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const k = Number(process.argv[2]);
  assert([21,22].includes(k));
  const expected = JSON.parse(readFileSync(new URL('matrix/root-bounds-' + k + '.json',import.meta.url)));
  const result = rootScores(k,exactCap23());
  assert.deepEqual(result,expected);
  console.log(JSON.stringify(result));
}
