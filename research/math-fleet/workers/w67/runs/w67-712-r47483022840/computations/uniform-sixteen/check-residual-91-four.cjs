'use strict';

function bits(mask) {
  let count = 0;
  for (; mask; mask &= mask - 1) ++count;
  return count;
}

// No point belongs to three exceptions, so intersection multiplicities and
// the unused points of each of the four triples determine the whole type.
function intersectionTypes() {
  const pairs = [3, 5, 9, 6, 10, 12];
  const byKey = new Map();
  for (let encoded = 1; encoded < 729; ++encoded) {
    let digits = encoded;
    const rows = [], used = [0, 0, 0, 0];
    for (const pair of pairs) {
      const count = digits % 3;
      digits = Math.floor(digits / 3);
      for (let i = 0; i < count; ++i) rows.push(pair);
      for (let i = 0; i < 4; ++i) if (pair & (1 << i)) used[i] += count;
    }
    if (used.some(n => n > 3) || rows.some(a => rows.some(b => (a | b) === 15))) continue;
    for (let i = 0; i < 4; ++i) for (let j = used[i]; j < 3; ++j) rows.push(1 << i);
    let best = null;
    function rename(order) {
      if (order.length === 4) {
        const words = rows.map(word => order.reduce((out, to, from) =>
          out | (((word >> from) & 1) << to), 0)).sort((a, b) => a - b);
        const key = String.fromCharCode(...words);
        if (best === null || key < best) best = key;
        return;
      }
      for (let i = 0; i < 4; ++i) if (!order.includes(i)) rename([...order, i]);
    }
    rename([]);
    if (!byKey.has(best)) byKey.set(best, Array.from(best, ch => ch.charCodeAt(0)));
  }
  return [...byKey.values()].sort((a, b) => a.join(',').localeCompare(b.join(','), 'en'));
}

function screen(incidence) {
  const rows = incidence.slice().sort((a, b) => bits(b) - bits(a) || a - b);
  while (rows.length < 16) rows.push(0);
  const covers = [];
  for (let mask = 1; mask < (1 << 16); ++mask) {
    if (bits(mask) > 4 || covers.some(smaller => (smaller & mask) === smaller)) continue;
    let hit = 0;
    for (let i = 0; i < 16; ++i) if (mask & (1 << i)) hit |= rows[i];
    if (hit === 15) covers.push(mask);
  }

  const blanks = Array(16);
  let calls = 0, survivors = 0;
  function assign(i, sum, budget) {
    ++calls;
    if (sum + 2 * (16 - i) > 58 || sum + 9 * (16 - i) < 58 || budget > 16) return;
    for (const mask of covers) {
      let coverCost = 0;
      for (let j = 0; j < 16; ++j) {
        if (mask & (1 << j)) coverCost += (j < i ? blanks[j] : 9) - 1;
      }
      if (coverCost < 13) return;
    }
    if (i === 16) { ++survivors; return; }
    const start = i > 0 && rows[i] === rows[i - 1] ? blanks[i - 1] : 2;
    for (let b = start; b <= 9; ++b) {
      const floor = Math.max(0, Math.ceil((4 - b) / 2), 4 * b - 20 - bits(rows[i]));
      if (budget + floor > 16) continue;
      blanks[i] = b;
      assign(i + 1, sum + b, budget + floor);
    }
  }
  assign(0, 0, 0);
  return {incidence, calls, survivors};
}

function run() {
  const types = intersectionTypes().map(screen);
  if (types.length !== 7 || types.some(type => type.survivors !== 0)) {
    throw Error('Unexpected four-hole result');
  }
  return {types, calls: types.reduce((n, type) => n + type.calls, 0), survivors: 0};
}

console.log(JSON.stringify(run(), null, 2));
