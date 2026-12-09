'use strict';

const assert = require('node:assert/strict');
const {directReplay} = require('./rank-unit-forward.js');
const expected = require('./rank-seven.json');

function inclusiveParity(bits, carry) {
  bits ^= bits << 1;
  bits ^= bits << 2;
  bits ^= bits << 4;
  bits ^= bits << 8;
  bits ^= bits << 16;
  return carry ? ~bits : bits;
}

function easternColumn(westA, westB, flip) {
  const blocksA = [];
  const blocksB = [];
  let a = 0;
  let b = 0;
  do {
    const childA = new Uint32Array(westA.length);
    const childB = new Uint32Array(westA.length);
    for (let j = 0; j < westA.length; j++) {
      const secondWest = westB[j] ^ flip;
      const nextA = inclusiveParity(westA[j] | secondWest, a);
      const nextB = inclusiveParity(nextA | secondWest, b);
      childA[j] = (nextA << 1) | a;
      childB[j] = (nextB << 1) | b;
      a = nextA >>> 31;
      b = nextB >>> 31;
    }
    blocksA.push(childA);
    blocksB.push(childB);
    assert(blocksA.length <= 4);
  } while (a !== 0 || b !== 0);
  function join(blocks) {
    if (blocks.length === 1) return blocks[0];
    const combined = new Uint32Array(westA.length * blocks.length);
    blocks.forEach((block, i) => combined.set(block, i * westA.length));
    return combined;
  }
  return [join(blocksA), join(blocksB)];
}

function temporalReplay(widthLimit) {
  const layers = [];
  function visit(a, b, flip, width, word, modulus, units) {
    if (layers.length < width) layers.push([]);
    layers[width - 1].push({word, modulus, units});
    if (width === widthLimit) return;
    const [childA, childB] = easternColumn(a, b, flip);
    const period = 32 * childA.length;
    const childModulus = Math.max(modulus, period / 128);
    const retained = [];
    for (const base of units) {
      for (let unit = base; unit < childModulus; unit += modulus) {
        const t = (128 * unit) % period;
        const twice = (2 * t) % period;
        if (((childA[t >>> 5] >>> (t & 31)) & 1) === 0 &&
            ((childA[twice >>> 5] >>> (twice & 31)) & 1) === 0) retained.push(unit);
      }
    }
    if (retained.length > 0) {
      visit(childA, childB, 0, width + 1, word, childModulus, retained);
      visit(childA, childB, -1, width + 1, word + 2 ** width, childModulus, retained);
    }
  }
  // Starting with 32 copies of the constant anchor permits ordinary machine-word scans.
  visit(Uint32Array.of(0), Uint32Array.of(0xffffffff), 0, 1, 1, 2, [1]);
  return layers;
}

function unionOfClasses(rows) {
  let modulus = Math.max(...rows.map(row => row.modulus));
  const units = new Set();
  for (const row of rows) {
    for (const unit of row.units) {
      for (let lift = unit; lift < modulus; lift += row.modulus) units.add(lift);
    }
  }
  while (modulus > 2) {
    const half = modulus / 2;
    if ([...units].some(u => !units.has((u + half) % modulus))) break;
    for (const unit of units) if (unit >= half) units.delete(unit);
    modulus = half;
  }
  return {modulus, units: [...units].sort((a, b) => a - b)};
}

const {layers, finalWords} = directReplay(32, 7);
assert.deepEqual(layers, expected.layers);
assert.deepEqual(finalWords, expected.finalWords);
const temporal = temporalReplay(32);
for (let i = 0; i < 32; i++) {
  const {words, modulus, units} = expected.layers[i];
  assert.equal(temporal[i].length, words);
  assert.deepEqual(unionOfClasses(temporal[i]), {modulus, units});
}
function ordered(rows) {
  return rows.map(({word, modulus, units}) => ({word, modulus, units: [...units].sort((a,b) => a-b)}))
    .sort((a,b) => a.word-b.word);
}
assert.deepEqual(ordered(temporal[31]), ordered(finalWords));
assert.equal(layers.reduce((s, row) => s + row.totalTicks, 0), 4560100605);
console.log('Both full width-32 enumerations agree on every layer, all units and all four terminal words.');
