'use strict';

const assert = require('node:assert/strict');
const expected = require('./rank-two.json');

function directReplay(limit) {
  let candidates = [1];
  const layers = [];
  const finalWords = [];
  for (let width = 1; width <= limit; width++) {
    const mask = 2 ** width - 1;
    const surviving = [];
    const parts = [];
    let common = 2;
    let maxPeriod = 0;
    let totalTicks = 0;
    for (const word of candidates) {
      let a = 0;
      let b = word;
      let period = 0;
      const zeros = new Set();
      do {
        if (a === 0) zeros.add(period);
        a ^= ((a | b) << 1) & mask;
        b ^= (a | (b << 1)) & mask;
        period++;
      } while (a !== 0 || b !== word);
      assert.equal(period & (period - 1), 0);
      totalTicks += period;
      maxPeriod = Math.max(maxPeriod, period);
      const modulus = Math.max(2, period / 4);
      const units = [];
      for (let unit = 1; unit < modulus; unit += 2) {
        if (zeros.has((4 * unit) % period) && zeros.has((8 * unit) % period)) units.push(unit);
      }
      if (units.length > 0) {
        surviving.push(word);
        parts.push({modulus, units});
        if (width === limit) finalWords.push({modulus, units, word});
        common = Math.max(common, modulus);
      }
    }
    const allowed = new Set();
    for (const {units, modulus} of parts) {
      for (const unit of units) {
        for (let lift = unit; lift < common; lift += modulus) allowed.add(lift);
      }
    }
    while (common > 2) {
      const half = common / 2;
      if (![...allowed].every(x => allowed.has((x + half) % common))) break;
      for (const x of allowed) if (x >= half) allowed.delete(x);
      common = half;
    }
    layers.push({
      width, words: surviving.length, modulus: common,
      units: [...allowed].sort((a, b) => a - b), maxPeriod, totalTicks
    });
    candidates = surviving.flatMap(word => [word, word + 2 ** width]);
  }
  return {layers, finalWords};
}

function columnReplay(limit) {
  const layers = Array.from({length: limit}, () => []);
  function extend(west, complement) {
    function sweep(start, output, offset) {
      let state = start;
      for (let i = 0; i < west.length; i++) {
        if (output !== null) output[offset + i] = state;
        const western = west[i] ^ complement;
        const a = (state >> 1) ^ ((western >> 1) | (western & 1));
        const b = (state & 1) ^ (a | (western & 1));
        state = 2 * a + b;
      }
      return state;
    }
    let blocks = 1;
    let state = sweep(0, null, 0);
    while (state !== 0) {
      state = sweep(state, null, 0);
      blocks++;
      if (blocks > 4) throw Error('The new pair failed to close');
    }
    let trace = new Uint8Array(blocks * west.length);
    for (let block = 0; block < blocks; block++) {
      state = sweep(state, trace, block * west.length);
    }
    while (trace.length > 1) {
      const half = trace.length / 2;
      let i = 0;
      while (i < half && trace[i] === trace[half + i]) i++;
      if (i !== half) break;
      trace = trace.subarray(0, half);
    }
    return trace;
  }
  function visit(west, flip, oldModulus, oldUnits, width) {
    layers[width - 1].push({modulus: oldModulus, units: oldUnits});
    if (width === limit) return;
    const child = extend(west, flip);
    const modulus = Math.max(oldModulus, child.length / 4);
    const units = [];
    for (const base of oldUnits) {
      for (let u = base; u < modulus; u += oldModulus) {
        if ((child[(4 * u) % child.length] & 2) === 0 &&
            (child[(8 * u) % child.length] & 2) === 0) units.push(u);
      }
    }
    if (units.length > 0) {
      visit(child, 0, modulus, units, width + 1);
      visit(child, 1, modulus, units, width + 1);
    }
  }
  visit(Uint8Array.of(1), 0, 2, [1], 1);
  return layers.map((parts, index) => {
    let modulus = Math.max(...parts.map(part => part.modulus));
    const units = new Set();
    for (const part of parts) for (const u of part.units) {
      for (let lift = u; lift < modulus; lift += part.modulus) units.add(lift);
    }
    while (modulus > 2) {
      const half = modulus / 2;
      if ([...units].some(u => !units.has((u + half) % modulus))) break;
      for (const u of units) if (u >= half) units.delete(u);
      modulus = half;
    }
    return {width: index + 1, words: parts.length, modulus, units: [...units].sort((a, b) => a - b)};
  });
}

function movingWhitePhases(word, period) {
  const width = 26;
  const a = Array(width).fill(0);
  const b = Array.from({length: width}, (_, i) => (word >>> i) & 1);
  const row = [1];
  for (let i = 1; i < width; i++) {
    row.push(a[i], b[i]);
    const oldA = [...a];
    const oldB = [...b];
    for (let j = 1; j < width; j++) {
      a[j] = oldA[j] ^ (oldA[j - 1] | oldB[j - 1]);
      b[j] = oldB[j] ^ (a[j] | oldB[j - 1]);
    }
  }
  let low = 0;
  let high = 0;
  row.forEach((bit, i) => {
    if (i < 32) low |= bit << i;
    else high |= bit << (i - 32);
  });
  function oddColumns(value) {
    let bits = (value >>> 1) & 0x55555555;
    bits = (bits | (bits >>> 1)) & 0x33333333;
    bits = (bits | (bits >>> 2)) & 0x0f0f0f0f;
    bits = (bits | (bits >>> 4)) & 0x00ff00ff;
    return (bits | (bits >>> 8)) & 0xffff;
  }
  // Bit k records failure for the phase that started k ticks earlier.
  let failures = 0;
  const white = [];
  for (let time = 0; time < period + width - 2; time++) {
    const odd = oddColumns(low) | (oddColumns(high) << 16);
    failures = (failures << 1) | odd;
    if (time >= width - 2 && (failures & (1 << (width - 2))) === 0) {
      white.push((period - (time - width + 2)) % period);
    }
    const leftOne = (high << 1) | (low >>> 31);
    const leftTwo = (high << 2) | (low >>> 30);
    high ^= leftOne | leftTwo;
    low ^= (low << 1) | (low << 2);
  }
  return white.sort((a, b) => a - b);
}

function classifyOrbits(finalWords) {
  const plus = new Set();
  const minus = new Set();
  for (const {word, units, modulus} of finalWords) {
    assert.equal(modulus, 2097152);
    assert.equal(units.length, 1);
    if (units[0] === 1) plus.add(word);
    else {
      assert.equal(units[0], modulus - 1);
      minus.add(word);
    }
  }
  const mask = 2 ** 26 - 1;
  const unseen = new Set(plus);
  const classes = [];
  while (unseen.size > 0) {
    const w = unseen.values().next().value;
    let a = 0;
    let b = w;
    let t = 0;
    const visits = [];
    const rets = [];
    const white = [];
    do {
      if (a === 0) white.push(t);
      if (a === 0 && plus.has(b)) {
        visits.push([t, b]);
        unseen.delete(b);
      }
      if (a === 0 && minus.has(b)) rets.push([t, b]);
      a ^= ((a | b) << 1) & mask;
      b ^= (a | (b << 1)) & mask;
      t++;
    } while (a !== 0 || b !== w);
    classes.push({w, t, visits, rets, white});
  }
  return classes;
}

const {layers, finalWords} = directReplay(expected.layers.length);
assert.deepEqual(layers, expected.layers);
assert.deepEqual(finalWords, expected.finalWords);
const scalar = columnReplay(expected.layers.length);
assert.deepEqual(scalar, layers.map(({width, words, modulus, units}) => ({width, words, modulus, units})));
assert.deepEqual(scalar.at(-1), {width: 26, words: 8, modulus: 2097152, units: [1, 2097151]});
assert.equal(layers.reduce((sum, row) => sum + row.totalTicks, 0), 414213885);
const orbits = classifyOrbits(finalWords);
assert.deepEqual(orbits, expected.orbits);
for (const orbit of orbits) {
  assert.equal(orbit.t, 8388608);
  assert.deepEqual(orbit.visits, [[0, orbit.w]]);
  assert.equal(orbit.rets.length, 1);
  assert.equal(orbit.rets[0][0], 8);
  assert.equal(orbit.white.length, 10);
  assert.deepEqual(movingWhitePhases(orbit.w, orbit.t), orbit.white);
  const times = new Set(orbit.white);
  const progressions = [];
  for (const start of times) {
    for (const middle of times) {
      const step = (middle - start + orbit.t) % orbit.t;
      if (step > 0 && times.has((middle + step) % orbit.t)) progressions.push([start, step]);
    }
  }
  assert.deepEqual(progressions, [[0, 4], [8, orbit.t - 4]]);
}
console.log('Both traversals agree at every width through 26. Exactly four dyadic cycles realize the two terminal lag classes.');
