import assert from "node:assert/strict";

function driverBit(word, time, period) {
  return (word >>> (time % period)) & 1;
}

function westTrace(seed, word, period, horizon) {
  let row = seed;
  let trace = 0;
  for (let time = 0; time < horizon; time++) {
    trace |= (row & 1) << time;
    const rightNeighbors = (row << 1) | driverBit(word, time, period);
    row = (row >>> 1) ^ (row | rightNeighbors);
  }
  return trace;
}

function splitTrace(trace, period, width) {
  return Array.from({ length: period }, (_, phase) => {
    let column = 0;
    for (let i = 0; i < width; i++) {
      column |= ((trace >>> (i * period + phase)) & 1) << i;
    }
    return column;
  });
}

function flags(columns, marker) {
  let word = 0;
  for (let phase = 0; phase < columns.length; phase++) {
    if (columns[phase] === marker) word |= 1 << phase;
  }
  return word;
}

function hasAdjacentPair(word, period) {
  const rotate = ((word << 1) | (word >>> (period - 1))) & ((1 << period) - 1);
  return (word & rotate) !== 0;
}

// Bit t of the initial half-row first affects the observed site at time t.
// Run the selected experiment with the as-yet-unknown bit set to zero.
function reconstruct(columns, period, width) {
  const word = flags(columns, (1 << width) - 1);
  let seed = 0;
  for (let time = 0; time < period * width; time++) {
    const marked = driverBit(word, time, period);
    const required = marked
      ? 1 ^ driverBit(word, time + 1, period)
      : (columns[time % period] >>> Math.floor(time / period)) & 1;
    const guessed = (westTrace(seed, marked ? word : 0, period, time + 1) >>> time) & 1;
    seed |= (guessed ^ required) << time;
  }
  return seed;
}

function cyclicTableCount(period, alphabet) {
  let previous = 2;
  let current = alphabet - 1;
  for (let n = 0; n < period; n++) {
    const next = (alphabet - 1) * (previous + current);
    previous = current;
    current = next;
  }
  return alphabet ** period - previous;
}

function test(period, width) {
  const horizon = period * width;
  const alphabet = 1 << width;
  const marker = alphabet - 1;
  const initialRows = 1 << horizon;
  const wordCount = 1 << period;
  const produced = new Map();
  const phases = [];
  for (let word = 0; word < wordCount; word++) {
    let active = 0;
    let required = 0;
    for (let time = 0; time < horizon; time++) {
      active |= driverBit(word, time, period) << time;
      required |= (1 ^ driverBit(word, time + 1, period)) << time;
    }
    phases.push({ active, required });
  }

  let full = 0;
  let extra = 0;
  let isolated = 0;
  let certificates = 0;
  for (let seed = 0; seed < initialRows; seed++) {
    const autonomous = splitTrace(westTrace(seed, 0, period, horizon), period, width);
    if (autonomous.includes(marker)) continue;
    isolated++;
    let missed = false;
    for (let word = 1; word < wordCount; word++) {
      const trace = westTrace(seed, word, period, horizon);
      const { active, required } = phases[word];
      if (((trace ^ required) & active) !== 0) continue;
      assert(hasAdjacentPair(word, period));
      missed = true;
      const data = autonomous.map((v, phase) => driverBit(word, phase, period) ? marker : v);
      const index = data.reduce((sum, v, phase) => sum + v * alphabet ** phase, 0);
      assert.equal(flags(data, marker), word);
      assert.equal(reconstruct(data, period, width), seed);
      assert(!produced.has(index));
      produced.set(index, seed);
      certificates++;
    }
    if (missed) extra++;
    else full++;
  }

  let adjacent = 0;
  for (let table = 0; table < initialRows; table++) {
    const columns = Array.from({ length: period }, (_, phase) => (table >>> (phase * width)) & marker);
    if (hasAdjacentPair(flags(columns, marker), period)) adjacent++;
  }
  const coarse = period * alphabet ** (period - 2);
  assert.equal(isolated, marker ** period);
  assert.equal(full + extra, isolated);
  assert.equal(new Set(produced.values()).size, extra);
  assert.equal(certificates, produced.size);
  assert.equal(adjacent, cyclicTableCount(period, alphabet));
  assert(extra <= produced.size && produced.size <= adjacent && adjacent <= coarse);
  return {
    period, observationsPerPhase: width, initialRows, full, extra, encodedTables: produced.size,
    survivingWordCertificates: certificates, cyclicTableBound: adjacent, coarseBound: coarse,
  };
}


const cases = [];
for (let period = 2; period <= 8; period++) {
  for (let width = 0; period * width <= 16; width++) cases.push(test(period, width));
}
const result = {
  cases,
  initialRows: cases.reduce((n, q) => n + q.initialRows, 0),
  decodedCertificates: cases.reduce((n, q) => n + q.survivingWordCertificates, 0),
};
console.log(JSON.stringify(result, null, 2));
