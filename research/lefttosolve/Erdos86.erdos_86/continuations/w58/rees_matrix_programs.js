"use strict";

const ZERO = 0;
const UNIT = 1;
const ABSENT = -1;

function requireEqual(left, right, label) {
  if (left !== right) {
    throw Error(label + ": " + left + " != " + right);
  }
}

// The two-by-two sandwich entries are indexed by column of the first
// letter and row of the second. Group elements are numbered from zero.
function rees(groupSize, groupMul, sandwich) {
  const triples = [null, null];
  const encode = (row, group, column) => 2 + 2 * (row * groupSize + group) + column;
  for (let row = 0; row < 2; row++) {
    for (let group = 0; group < groupSize; group++) {
      for (let column = 0; column < 2; column++) {
        triples[encode(row, group, column)] = {row, group, column};
      }
    }
  }
  function multiply(a, b) {
    if (a === ZERO || b === ZERO) return ZERO;
    if (a === UNIT) return b;
    if (b === UNIT) return a;
    const left = triples[a], right = triples[b];
    const entry = sandwich[2 * left.column + right.row];
    if (entry === ABSENT) return ZERO;
    return encode(left.row, groupMul(groupMul(left.group, entry), right.group), right.column);
  }
  const table = triples.map((_, a) => triples.map((__, b) => multiply(a, b)));
  return {triples, encode, table, sandwich, groupMul};
}

function direct(model, word) {
  return word.reduce((acc, letter) => model.table[acc][letter], UNIT);
}

// Run the compiled alternating group letters and gated sandwich entries.
// In the identity-free mode only consecutive physical positions are used.
function compiled(model, word, identityFree) {
  let group = 0, first = null, last = null, killed = word.includes(ZERO);
  for (let i = 0; i < word.length; i++) {
    const curr = model.triples[word[i]];
    if (!curr) continue;
    if (first === null) first = curr.row;
    last = curr.column;
    group = model.groupMul(group, curr.group);
    const limit = identityFree ? Math.min(i + 2, word.length) : word.length;
    for (let j = i + 1; j < limit; j++) {
      const next = model.triples[word[j]];
      if (!next) continue;
      let consecutive = true;
      for (let k = i + 1; k < j; k++) {
        if (word[k] !== UNIT) consecutive = false;
      }
      if (!consecutive) continue;
      const entry = model.sandwich[2 * curr.column + next.row];
      if (entry === ABSENT) killed = true;
      else group = model.groupMul(group, entry);
    }
  }
  if (killed) return ZERO;
  return first === null ? UNIT : model.encode(first, group, last);
}

function checkWords(model, limit) {
  let all = 0, identityFree = 0;
  const word = [];
  function visit(hasIdentity) {
    const value = direct(model, word);
    requireEqual(compiled(model, word, false), value, "guarded product");
    all++;
    if (!hasIdentity) {
      requireEqual(compiled(model, word, true), value, "adjacent product");
      identityFree++;
    }
    if (word.length === limit) return;
    for (let letter = 0; letter < model.triples.length; letter++) {
      word.push(letter);
      visit(hasIdentity || letter === UNIT);
      word.pop();
    }
  }
  visit(false);
  return {all, identityFree};
}

const cyclic2 = (a, b) => (a + b) % 2;
const trivial = rees(1, () => 0, [0, 0, 0, ABSENT]);
const trivialWords = checkWords(trivial, 7);
let cyclicModels = 0, cyclicWords = 0, cyclicIdentityFree = 0;
for (const a of [ABSENT, 0, 1]) for (const b of [ABSENT, 0, 1]) {
  for (const c of [ABSENT, 0, 1]) for (const d of [ABSENT, 0, 1]) {
    const count = checkWords(rees(2, cyclic2, [a, b, c, d]), 3);
    cyclicModels++;
    cyclicWords += count.all;
    cyclicIdentityFree += count.identityFree;
  }
}

// r^a s^b, with s r s = r^{-1}.
function dihedralMul(x, y) {
  const a = x % 4, b = x >> 2, c = y % 4, d = y >> 2;
  return ((a + (b ? -c : c) + 4) % 4) + 4 * (b ^ d);
}
const dihedral = rees(8, dihedralMul, [1, 4, 5, ABSENT]);
const dihedralWords = checkWords(dihedral, 4);

function checkUniversal(model, n) {
  const left = model.encode(0, 0, 1), right = model.encode(1, 0, 0);
  const filler = model.encode(0, 0, 0);
  const size = 2 ** n, blocks = [];
  for (let y = 0; y < size; y++) {
    blocks[y] = [];
    for (let x = 0; x < size; x++) {
      const word = [left];
      for (let j = 0; j < n; j++) {
        word.push(((x ^ y) & (1 << j)) !== 0 ? filler : UNIT);
      }
      word.push(right);
      blocks[y][x] = direct(model, word);
      requireEqual(blocks[y][x], x === y ? ZERO : filler, "forbidden point");
    }
  }
  for (let accepted = 0; accepted < 2 ** size; accepted++) {
    for (let x = 0; x < size; x++) {
      let result = UNIT;
      for (let y = 0; y < size; y++) {
        if (!(accepted & (1 << y))) result = model.table[result][blocks[y][x]];
      }
      requireEqual(result !== ZERO, Boolean(accepted & (1 << x)), "truth table");
    }
  }
  return {bits: n, blockInputs: size * size, truthTables: 2 ** size,
          truthTableInputs: size * (2 ** size)};
}

const universal = Array.from({length: 5}, (_, n) => checkUniversal(trivial, n));
console.log(JSON.stringify({trivialWords, cyclicModels, cyclicWords, cyclicIdentityFree,
                            dihedralWords, universal}, null, 2));
