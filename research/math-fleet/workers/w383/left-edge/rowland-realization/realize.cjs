"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

// Build a phase of the joint periodic prefix from left to right.
// A word is stored with time zero first. c[t+1] = a[t] XOR (b[t] OR c[t]).
function integrate(a, b, initial) {
  let bit = initial;
  const word = [];
  for (let t = 0; t < a.length; ++t) {
    word.push(bit);
    bit = a[t] ^ (b[t] | bit);
  }
  return { end: bit, word };
}

function construct(width) {
  let a = [0], b = [1];
  const seedBits = [1], forks = [], doublings = [];
  for (let column = 2; column <= width; ++column) {
    const zero = integrate(a, b, 0), one = integrate(a, b, 1);
    let word;
    if (zero.end === one.end) {
      word = zero.end === 0 ? zero.word : one.word;
    } else if (zero.end === 1) {
      a = a.concat(a);
      b = b.concat(b);
      word = integrate(a, b, 0).word;
      doublings.push([column, a.length]);
    } else {
      forks.push({ column, a: a.join(""), b: b.join(""),
        zero: zero.word.join(""), one: one.word.join("") });
      word = zero.word;
    }
    seedBits.push(word[0]);
    a = b;
    b = word;
  }
  return { seed: BigInt("0b" + seedBits.reverse().join("")), doublings, forks };
}

function inspect(seed, width, columns, maxTime) {
  const limit = (1n << BigInt(width)) - 1n;
  const states = Array(16);
  let x = seed & limit;
  for (let t = 0; t <= maxTime; ++t) {
    if (t >= 16 && x === states[t % 16]) {
      const start = t - 16;
      const words = columns.map(column => {
        const bit = BigInt(column - 1);
        const word = Array.from({ length: 16 }, (_, i) =>
          String(Number((states[(start + i) % 16] >> bit) & 1n))).join("");
        const least = Array.from({ length: 16 }, (_, j) => j + 1).find(d =>
          Array.from(word).every((v,i) => v === word[(i + d) % 16]));
        return { column, word, least, weight: Array.from(word).filter(v => v === "1").length };
      });
      return { width, first16ReturnFrom: start, words };
    }
    states[t % 16] = x;
    x = ((x << 2n) ^ ((x << 1n) | x)) & limit;
  }
  throw Error("No validated return within requested bound");
}

const first = construct(53209);
assert.deepEqual(first.doublings, [[4,2],[9,4],[30,8],[401,16]]);
assert.deepEqual(first.forks.map(f => f.column), [53209]);
const alternative = first.seed ^ (1n << 53208n);
const base = inspect(first.seed, 53209, [53207,53208,53209], 16);
const flip = inspect(alternative, 53209, [53207,53208,53209], 16);
const later = [first.seed, alternative, 1n].map(s =>
  inspect(s, 53562, [53209,53562], 72000));
assert.deepEqual([base.words[2].weight, flip.words[2].weight], [4,12]);
assert.deepEqual(later.map(v=>v.first16ReturnFrom), [551,481,71609]);
assert.deepEqual(later.map(v=>v.words[1].least), [16,8,16]);
assert.equal(first.seed.toString(16),
  fs.readFileSync(path.join(__dirname,"seed.hex"),"utf8").trim());
console.log(JSON.stringify({doublings:first.doublings, early:[base,flip], later},null,2));
