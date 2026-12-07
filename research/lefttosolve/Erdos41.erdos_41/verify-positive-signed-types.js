"use strict";

function multisets(n, k, visit) {
  const indices = [];
  function add(lower) {
    if (indices.length === k) {
      visit(indices);
      return;
    }
    for (let i = lower; i < n; ++i) {
      indices.push(i);
      add(i);
      indices.pop();
    }
  }
  add(0);
}

function partitions(n, upper = n) {
  if (!n) return [[]];
  const out = [];
  for (let a = Math.min(n, upper); a >= 1; --a)
    for (const tail of partitions(n - a, a)) out.push([a, ...tail]);
  return out;
}

function typeOf(indices) {
  const multiplicities = [];
  for (let i = 0; i < indices.length; ) {
    let j = i + 1;
    while (j < indices.length && indices[j] === indices[i]) ++j;
    multiplicities.push(j - i);
    i = j;
  }
  return multiplicities.sort((a, b) => b - a).join("+");
}

function check(row, h, limit) {
  const sums = new Set();
  multisets(row.length, h, ids => {
    const u = ids.reduce((a, i) => a + row[i], 0n);
    if (sums.has(u)) throw Error("ordinary sum collision");
    sums.add(u);
  });
  const types = new Map();
  multisets(row.length, h - 1, ids => {
    const low = ids.reduce((a, i) => a + row[i], 0n);
    for (const high of row) {
      const y = high - low;
      if (y <= 0n || y > limit) continue;
      if (types.has(Number(y))) throw Error("repeated signed representation");
      types.set(Number(y), typeOf(ids));
    }
  });
  return {types, sums: sums.size};
}

function markerScale(row, h, offset, limit) {
  return BigInt(10 * h) * (1n + row.reduce((a, b) => a > b ? a : b) + offset + limit);
}

function appendType(row, h, y, shape, limit) {
  const Q = BigInt(10 * h * h + 7);
  const lows = shape.map((_, j) => Q ** BigInt(j + 1));
  const top = lows.reduce((a, x, j) => a + BigInt(shape[j]) * x, 0n);
  const T = markerScale(row, h, BigInt(y), limit);
  row.push(...lows.map(x => T * x), T * top + BigInt(y));
}

function appendGapWitness(row, h, d, limit) {
  const r = h - 1;
  const Q = BigInt(10 * h * h + 7);
  const v = Array.from({length: 2 * r - 1}, (_, j) => Q ** BigInt(j + 1));
  v.push(v.reduce((t, x, i) => t + (i < r ? x : -x), 0n));
  const absolute = v.reduce((a, b) => a > (b < 0n ? -b : b) ? a : (b < 0n ? -b : b), 0n);
  const C = BigInt(20 * h) * (1n + absolute);
  const T = markerScale(row, h, BigInt(d), limit);
  row.push(...v.map((x, i) => T * (x + C) + (i === 0 ? BigInt(d) : 0n)));
}

function audit(h, last, limit) {
  const row = [0n, 1n, BigInt(h + 2)];
  const shapes = partitions(h - 1);
  let state = check(row, h, limit), added = 0, forcedGaps = 0;
  for (let y = 1; y <= last; ++y) {
    const old = new Map(state.types);
    if (y % 5 !== 0 && !state.types.has(y)) {
      const shape = shapes[added % shapes.length];
      appendType(row, h, y, shape, limit);
      old.set(y, shape.join("+"));
      ++added;
    }
    if (y === Math.floor(last / 2)) {
      let d = 1;
      while (row.some(a => row.some(b => a - b === BigInt(d)))) ++d;
      appendGapWitness(row, h, d, limit);
      ++forcedGaps;
    }
    state = check(row, h, limit);
    if (old.size !== state.types.size ||
        [...old].some(([label, shape]) => state.types.get(label) !== shape))
      throw Error("unexpected new bounded label, or incorrect programmed type");
  }
  if (added < shapes.length) throw Error("partition coverage incomplete");
  let ledger = 0;
  for (const shape of state.types.values()) ledger += shape.split("+").length;
  const positiveDifferences = new Set();
  multisets(row.length, h - 2, ids => {
    const low = ids.reduce((t, i) => t + row[i], 0n);
    for (const a of row) if (a > low) positiveDifferences.add(a - low);
  });
  let actual = 0;
  for (const a of row)
    for (const d of positiveDifferences)
      if (d > a && d <= a + limit) ++actual;
  if (actual !== ledger || ledger > (h - 1) * Number(limit))
    throw Error("forward incidence ledger failed");
  return {h, vertices: row.length, programmed: added, gapGadgets: forcedGaps,
          checkedUnsignedSums: state.sums, signedLabels: state.types.size,
          forwardIncidences: ledger, endpointDigits: Math.max(...row.map(x => x.toString().length))};
}

for (const [h, count] of [[3, 19], [4, 11], [5, 14]]) console.log(JSON.stringify(audit(h, count, 128n)));
