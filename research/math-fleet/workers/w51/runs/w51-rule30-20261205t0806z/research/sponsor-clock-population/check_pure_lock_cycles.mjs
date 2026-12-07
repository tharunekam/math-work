import {strict as assert} from "node:assert";

function bit(row, index) {
  return Number((row >> BigInt(index)) & 1n);
}

function reconstructColumns(gateWord, spatialPeriod) {
  const gate = [...gateWord].map(Number);
  const ticks = 2 * gate.length;
  const mask = (1n << BigInt(ticks)) - 1n;
  let previous = 0n;
  let column = 0n;
  for (let t = 0; t < ticks; t++) {
    if (t % 2 === 0 || gate[(t - 1) / 2] === 0) column |= 1n << BigInt(t);
  }

  const states = new Map();
  const columns = [];
  for (;;) {
    const pair = (previous << BigInt(ticks)) | column;
    if (states.has(pair)) {
      assert.equal(states.get(pair), 1);
      assert.equal(columns.length - 1, spatialPeriod);
      return columns.slice(0, spatialPeriod);
    }
    assert(columns.length < spatialPeriod + 2);
    states.set(pair, columns.length);
    columns.push(column);
    const shiftedTime = (column >> 1n) | ((column & 1n) << BigInt(ticks - 1));
    [previous, column] = [column, (shiftedTime ^ (column | previous)) & mask];
  }
}

function checkRing(columns, ticks) {
  const width = columns.length;
  const mask = (1n << BigInt(width)) - 1n;
  const rowAt = t => columns.reduce((row, c, i) => row | (BigInt(bit(c, t)) << BigInt(i)), 0n);
  const initial = rowAt(0);
  const rows = [];
  let row = initial;
  for (let t = 0; t < ticks; t++) {
    assert.equal(row, rowAt(t));
    rows.push(row.toString(16));
    const far = (row >> 1n) | ((row & 1n) << BigInt(width - 1));
    const near = ((row << 1n) & mask) | (row >> BigInt(width - 1));
    row = far ^ (row | near);
  }
  assert.equal(row, initial);
  for (let shift = 1; shift < width; shift++) {
    const translated = (initial >> BigInt(shift)) | ((initial << BigInt(width - shift)) & mask);
    assert.notEqual(translated, initial);
  }
  return rows;
}

function checkPhysical(seed, word, columns) {
  const width = columns.length;
  const ticks = 2 * word.length;
  const h = 2 * width + 2;
  const origin = h + 2;
  let row = (1n << BigInt(origin)) | (BigInt(seed) << BigInt(origin + 1));
  for (let j = 1; j <= h; j++) {
    if (bit(columns[(j - 1) % width], 0)) row |= 1n << BigInt(origin - j);
  }
  let comparisons = 0;
  for (let t = 0; t <= h; t++) {
    assert.equal(bit(row, origin), Number(t % 2 === 0));
    if (t % 2 === 1) assert.equal(bit(row, origin + 1), Number(word[((t - 1) / 2) % word.length]));
    for (let j = 1; j <= Math.min(width, h - t); j++) {
      assert.equal(bit(row, origin - j), bit(columns[j - 1], t % ticks));
      comparisons++;
    }
    row = (row << 1n) ^ (row | (row >> 1n));
  }
  return {full_line_center_samples: h + 1, full_line_western_samples: comparisons};
}

function certify(seed, gate, width, mass) {
  const columns = reconstructColumns(gate, width);
  assert.equal(columns.filter(c => bit(c, 0)).length, mass);
  const rows = checkRing(columns, 2 * gate.length);
  return {seed: String(seed), gate_word: gate, western_period: width, temporal_period: 2 * gate.length,
    black_sites_at_origin_time: mass, western_rows: rows, ...checkPhysical(seed, gate, columns),
    nontrivial_initial_row_rotations: []};
}
const results = [certify(28998, "00100", 155, 88), certify(1891, "0001010", 728, 389),
  certify(3793493, "0001010", 728, 389)];
assert.deepEqual(results[1].western_rows, results[2].western_rows);
console.log(JSON.stringify(results, null, 2));
