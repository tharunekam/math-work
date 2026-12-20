'use strict';

const assert = require('node:assert/strict');
const expected = require('./rank-seven-suffix.json');
const prefix = require('./rank-seven.json');

function blockMaps() {
  const count = 64;
  const size = 8;
  const letters = [];
  for (let symbol = 0; symbol < 3; symbol++) {
    const image = new Uint8Array(count);
    for (let state = 0; state < count; state++) {
      const a = state & 7;
      const b = state >>> 3;
      const nextA = a ^ ((((a | b) << 1) | Number(symbol !== 0)) & 7);
      const nextB = b ^ ((nextA | (b << 1) | Number(symbol === 2)) & 7);
      image[state] = nextA | (nextB << 3);
    }
    letters.push(image);
  }
  let table = Uint8Array.from({length: count}, (_, i) => i);
  for (let depth = 0; depth < size; depth++) {
    const next = new Uint8Array(3 * table.length);
    for (let word = 0; word < table.length / count; word++) {
      for (let symbol = 0; symbol < 3; symbol++) {
        const base = (3 * word + symbol) * count;
        for (let s = 0; s < count; s++) {
          next[base + s] = letters[symbol][table[word * count + s]];
        }
      }
    }
    table = next;
  }
  const period = 134217728;
  const lag = 17187968;
  const roots = [Uint8Array.from({length: count}, (_, i) => i), Uint8Array.from({length: count}, (_, i) => i)];
  const snapshots = [];
  let westA = 0;
  let westB = 0x52c6096f;
  for (let t = 0; t < period; t += size) {
    let code0 = 0;
    let code1 = 0;
    for (let j = 0; j < size; j++) {
      const a = westA >>> 31;
      const b = westB >>> 31;
      code0 = 3 * code0 + (b === 1 ? 2 : a);
      code1 = 3 * code1 + (b === 0 ? 2 : a);
      westA ^= (westA | westB) << 1;
      westB ^= westA | (westB << 1);
    }
    const first = roots[0];
    const second = roots[1];
    const base0 = code0 * count;
    const base1 = code1 * count;
    for (let s = 0; s < count; s++) {
      first[s] = table[base0 + first[s]];
      second[s] = table[base1 + second[s]];
    }
    if (t + size === lag || t + size === 2 * lag || t + size === period) {
      snapshots.push(roots.map(map => [...map]));
    }
  }
  assert.equal(westA, 0);
  assert.equal(westB >>> 0, 0x52c6096f);
  return snapshots;
}

function laneMaps() {
  const period = 134217728;
  const lag = 17187968;
  const lowSites = 0x66666666;
  const laneStarts = 0x11111111;
  const trackA = new Int32Array(16);
  const trackB = new Int32Array(16);
  for (let side = 0; side < 2; side++) {
    for (let state = 0; state < 64; state++) {
      const group = 8 * side + (state >> 3);
      const shift = 4 * (state & 7);
      trackA[group] |= (state & 7) << shift;
      trackB[group] |= (state >> 3) << shift;
    }
  }
  const snapshots = [];
  let westA = 0;
  let westB = 0x52c6096f;
  for (let t = 1; t <= period; t++) {
    const wa = westA >>> 31;
    const wb = westB >>> 31;
    const inputA0 = (wa | wb) * laneStarts;
    const inputB0 = wb * laneStarts;
    const inputA1 = (wa | (wb ^ 1)) * laneStarts;
    const inputB1 = (wb ^ 1) * laneStarts;
    for (let group = 0; group < 16; group++) {
      const oldA = trackA[group];
      const oldB = trackB[group];
      const nextA = oldA ^ (((oldA | oldB) << 1) & lowSites) ^ (group < 8 ? inputA0 : inputA1);
      trackA[group] = nextA;
      trackB[group] = oldB ^ (nextA | ((oldB << 1) & lowSites) | (group < 8 ? inputB0 : inputB1));
    }
    westA ^= (westA | westB) << 1;
    westB ^= westA | (westB << 1);
    if (t === lag || t === 2 * lag || t === period) {
      const maps = [];
      for (let side = 0; side < 2; side++) {
        const map = [];
        for (let state = 0; state < 64; state++) {
          const index = 8 * side + (state >> 3), shift = 4 * (state & 7);
          map.push(((trackA[index] >>> shift) & 7) | (((trackB[index] >>> shift) & 7) << 3));
        }
        if (new Set(map).size !== 64) throw Error('suffix map lost bijectivity');
        maps.push(map);
      }
      snapshots.push(maps);
    }
  }
  if (westA !== 0 || (westB >>> 0) !== 0x52c6096f) throw Error('wrong parent period');
  return snapshots;
}
function classifySuffix(maps) {
  const byWidth = [0,0,0,0];
  const phases = [];
  for (let side = 0; side < 2; side++) {
    const f = maps[2][side], g = maps[0][side], h = maps[1][side];
    for (let b = 0; b < 8; b++) {
      const start = b << 3, cycle = [];
      let state = start;
      do {cycle.push(state); state = f[state];} while (state !== start);
      for (let n = 0; n < cycle.length; n++) {
        const mid = g[cycle[n]], end = h[cycle[(2*n)%cycle.length]];
        const fail = (mid | end) & 7;
        const reach = fail === 0 ? 3 : 31 - Math.clz32(fail & -fail);
        byWidth[reach]++;
        phases.push({side, b, n, period:cycle.length, reach});
      }
    }
  }
  return {byWidth,phases};
}

function witness() {
  const lag = 17187968;
  let lowA = 0, highA = 0;
  let lowB = 0x52c6096f, highB = 3;
  const observations = [];
  for (let t = 1; t <= 2 * lag; t++) {
    const nextLowA = lowA ^ ((lowA | lowB) << 1);
    const nextHighA = highA ^ ((((highA | highB) << 1) | ((lowA | lowB) >>> 31)) & 3);
    const nextHighB = highB ^ ((nextHighA | (highB << 1) | (lowB >>> 31)) & 3);
    lowB ^= nextLowA | (lowB << 1);
    lowA = nextLowA;
    highA = nextHighA;
    highB = nextHighB;
    if (t === lag || t === 2 * lag) observations.push([t, lowA >>> 0, highA, lowB >>> 0, highB]);
  }
  return observations;
}

const positive = prefix.finalWords.filter(row => row.units[0] === 134281).map(row => row.word).sort((a,b) => a-b);
assert.deepEqual(positive, [0x52c6096f, 0xd2c6096f]);
const packed = blockMaps();
const scalar = laneMaps();
assert.deepEqual(packed, scalar);
assert.deepEqual(packed, expected.maps);
const classification = classifySuffix(packed);
assert.deepEqual(classification.byWidth, expected.reachedExtraSites);
assert.equal(classification.byWidth[3], 0);
assert(classification.byWidth[2] > 0);
assert.deepEqual(witness(), expected.witnessObservations);
console.log('All six suffix permutations agree by two methods. No positive or negative lift reaches width 35. The 34-site witness passed.');
