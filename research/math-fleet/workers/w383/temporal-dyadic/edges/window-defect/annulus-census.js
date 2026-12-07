// Run with node annulus-census.js. Bit j is the cell at physical site j - age.
const width = 53562;
const age = 71609;
const widthMask = (1n << BigInt(width)) - 1n;
function leftStep(row) {
  return ((row << 2n) ^ ((row << 1n) | row)) & widthMask;
}

let row = 1n;
for (let t = 0; t < age; t++) row = leftStep(row);
const start = row;
const words = Array(92).fill(0);
for (let t = 0; t < 16; t++) {
  const phase = (age + t) % 16;
  const strip = row >> 53450n;
  for (let j = 0; j < words.length; j++) {
    words[j] |= Number((strip >> BigInt(j)) & 1n) << phase;
  }
  row = leftStep(row);
}
if (row !== start || words[1] !== 27638 || words[2] !== 17855) {
  throw Error('The 16-step return or its two reference words failed');
}

const rotate = word => ((word << 1) & 65535) | (word >> 15);
const green = [1];
for (let i = 0; i < 15; i++) {
  const g = green[i];
  green.push(g ^ rotate(g) ^ rotate(rotate(g)));
}

// Matches Rule30Flux16.mask at every one of its eight independent output phases.
function response(offset, word) {
  let result = 0;
  for (let t = 0; t < 8; t++) {
    let bit = 0;
    for (let s = 0; s < 16; s++) {
      const coefficientRow = green[15 - ((s - t + 16) % 16)];
      const coefficient = (coefficientRow >> ((t - offset % 16 + 16) % 16)) & 1;
      bit ^= ((word >> s) & 1) & coefficient;
    }
    result |= bit << t;
  }
  return result;
}

const entries = [];
const mismatch = [0, 0, 0, 0];
let aggregate = 0;
for (let j = 53452; j <= 53540; j++) {
  const sourceWord = words[j - 53450] & words[j - 53449];
  const code = response(j + 1, sourceWord);
  const change = (code ^ (code >> 4)) & 15;
  entries.push({offset:j, source_word:sourceWord, response:code, lag4:change});
  aggregate ^= code;
  for (let t = 0; t < 4; t++) mismatch[t] += (change >> t) & 1;
}
if (aggregate !== 0x3c || mismatch.some(n => n % 2 !== 1)) {
  throw Error('The adjacent-cut prediction failed');
}

const always = entries.filter(a => a.lag4 === 15);
const primitive = entries.filter(a => ((a.source_word ^ (a.source_word >> 8)) & 255) !== 0);
const result = {
  age, width, first:53452, last:53540, pair_count:entries.length, accumulator:aggregate,
  phase_mismatch_counts:mismatch,
  terms_with_some_lag4_mismatch:entries.filter(a => a.lag4 !== 0).length,
  terms_with_every_lag4_mismatch:always.length,
  always_flipping_offsets:always.map(a => a.offset),
  pairs_with_primitive_period_16:primitive.length,
  entries, words
};
console.log(JSON.stringify(result, null, 2));
