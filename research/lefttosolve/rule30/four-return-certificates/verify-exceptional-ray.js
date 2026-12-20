'use strict';

const assert = require('node:assert/strict');

function scalarExtensions(left) {
  let first = 0;
  let second = 0;
  const trace = [0];
  for (let time = 1; time <= 8; time++) {
    const western = left[time - 1];
    first ^= (western >> 1) | (western & 1);
    second ^= first | (western & 1);
    if (time % 4 === 0 && first !== 0) return [];
    trace.push(2 * first + second);
  }
  return [trace, trace.map(value => value ^ 1)];
}

function scalarGraph() {
  const traces = [];
  const edges = [];
  const known = new Map();
  function intern(trace) {
    const key = trace.join('');
    if (!known.has(key)) {
      known.set(key, traces.length);
      traces.push(trace);
    }
    return known.get(key);
  }
  intern(Array(9).fill(1));
  for (let i = 0; i < traces.length; i++) {
    edges.push(scalarExtensions(traces[i]).map(intern));
  }
  const depth = Array(traces.length).fill(0);
  for (let pass = 0; pass < traces.length; pass++) {
    for (let i = 0; i < traces.length; i++) {
      if (depth[i] === 0 && edges[i].every(child => depth[child] > 0)) {
        depth[i] = 1 + Math.max(0, ...edges[i].map(child => depth[child]));
      }
    }
  }
  const visited = new Set();
  const symbols = [];
  let current = 0;
  let maximumDeadDepth = 0;
  while (!visited.has(current)) {
    visited.add(current);
    symbols.push(traces[current][0] & 1);
    const continuing = edges[current].filter(child => depth[child] === 0);
    assert.equal(continuing.length, 1);
    for (const child of edges[current]) {
      maximumDeadDepth = Math.max(maximumDeadDepth, depth[child]);
    }
    current = continuing[0];
  }
  const cycleStart = [...visited].indexOf(current);
  const cycle = symbols.slice(cycleStart);
  for (let i = 0; i < cycleStart + 5 * cycle.length; i++) {
    const symbol = i < cycleStart ? symbols[i] : cycle[(i - cycleStart) % cycle.length];
    assert.equal(symbol, Number('10010'[i % 5]));
  }
  return {reachable: traces.length, continuing: visited.size, cycleStart, maximumDeadDepth};
}

function unanchoredBulk() {
  const seed = Array.from('10010', Number);
  let first = Array(5).fill(0);
  let second = [...seed];
  const rows = [];
  for (let time = 0; time <= 20; time++) {
    rows.push([first.join(''), second.join('')]);
    const nextFirst = first.map((x, i) => x ^ (first[(i + 4) % 5] | second[(i + 4) % 5]));
    const nextSecond = second.map((x, i) => x ^ (nextFirst[i] | second[(i + 4) % 5]));
    first = nextFirst;
    second = nextSecond;
  }
  assert.equal(new Set(rows.slice(0, 20).map(row => row.join(''))).size, 20);
  assert.deepEqual(rows[0], rows[20]);
  const dyadicOffsets = [1, 2, 4, 8, 16, 12].map(time => {
    const [a, b] = rows[time];
    const offset = [0, 1, 2, 3, 4].find(h => {
      const site = (time + h) % 5;
      return a[site] !== '0' || b[site] !== String(seed[site]);
    });
    assert.notEqual(offset, undefined);
    return [time, offset];
  });
  return {rows, dyadicOffsets};
}

function directDyadicPeriods() {
  let a = 0;
  let b = 0;
  for (let i = 0; i < 32; i++) if ('10010'[i % 5] === '1') b |= 1 << i;
  const start = b;
  const rows = [];
  let previous = 0;
  for (let rank = 0; rank <= 25; rank++) {
    const time = 2 ** rank;
    for (let s = previous; s < time; s++) {
      a ^= (a | b) << 1;
      b ^= a | (b << 1);
    }
    const difference = a | (b ^ start);
    rows.push(difference === 0 ? 32 : 31 - Math.clz32(difference & -difference));
    previous = time;
  }
  return rows;
}

function movingRowPeriods() {
  // Invert the time-reversing chart one site at a time by scalar track evolution.
  const a = Array(32).fill(0);
  const b = Array.from({length: 32}, (_, i) => Number('10010'[i % 5]));
  const row = [1];
  for (let i = 1; i < 32; i++) {
    row.push(a[i], b[i]);
    const oldA = [...a];
    const oldB = [...b];
    for (let j = 1; j < 32; j++) {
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
  const initialLow = low;
  const initialHigh = high;
  const rows = [];
  let previous = 0;
  for (let rank = 0; rank <= 25; rank++) {
    const time = 2 ** rank;
    for (let s = previous; s < time; s++) {
      const leftOne = (high << 1) | (low >>> 31);
      const leftTwo = (high << 2) | (low >>> 30);
      high ^= leftOne | leftTwo;
      low ^= (low << 1) | (low << 2);
    }
    const dl = low ^ initialLow;
    const dh = (high ^ initialHigh) & 0x7fffffff;
    let firstChanged = 63;
    if (dl !== 0) firstChanged = 31 - Math.clz32(dl & -dl);
    else if (dh !== 0) firstChanged = 63 - Math.clz32(dh & -dh);
    rows.push(Math.ceil(firstChanged / 2));
    previous = time;
  }
  return rows;
}

const graph = scalarGraph();
const bulk = unanchoredBulk();
const dyadic = directDyadicPeriods();
assert.deepEqual(dyadic, movingRowPeriods());
assert.equal(graph.maximumDeadDepth, 3);
assert.equal(graph.reachable, 29);
assert.equal(graph.continuing, 9);
assert.deepEqual(bulk.dyadicOffsets, [[1, 0], [2, 0], [4, 0], [8, 2], [16, 0], [12, 0]]);
assert.deepEqual(dyadic.slice(20), [23, 24, 25, 26, 30, 32]);
const result = {graph, bulk, agreeingSitesAtDyadicTicks: dyadic};
console.log(JSON.stringify(result, null, 2));
