'use strict';

const partnerTables = new Map();

function tablesFor(ranks) {
  if (partnerTables.has(ranks)) return partnerTables.get(ranks);
  const size = 1 << ranks;
  const tables = [];
  for (let subset = 1; subset < size; subset++) {
    const levels = [];
    for (let rank = 0; rank < ranks; rank++) {
      if (subset & (1 << rank)) levels.push(rank);
    }
    const partner = Array(ranks).fill(0);
    levels.forEach((rank, index) => {
      partner[rank] = 1 << levels[levels.length - 1 - index];
    });
    const images = new Uint16Array(size);
    for (let mask = 1; mask < size; mask++) {
      const bit = mask & -mask;
      images[mask] = images[mask ^ bit] | partner[31 - Math.clz32(bit)];
    }
    tables.push(images);
  }
  partnerTables.set(ranks, tables);
  return tables;
}

function trapezoidProducts(n, diameters, ranks) {
  if (!Number.isInteger(ranks) || ranks < 2 || ranks > 9) throw Error("two to nine ranks required");
  const index = Array.from({length: n}, () => Array(n).fill(-1));
  let serial = 0;
  for (let a = 0; a < n; a++) {
    for (let b = a + 1; b < n; b++) index[a][b] = index[b][a] = serial++;
  }
  const largest = new Set(diameters.map(([a, b]) => index[a][b]));
  const records = [];
  for (let a = 0; a < n; a++) {
    for (let b = a + 1; b < n; b++) {
      for (let c = b + 1; c < n; c++) {
        for (let d = c + 1; d < n; d++) {
          if (!largest.has(index[a][c]) || !largest.has(index[b][d])) continue;
          const first = [index[a][b], index[c][d]];
          const second = [index[a][d], index[b][c]];
          records.push({gate: first, pair: second}, {gate: second, pair: first});
        }
      }
    }
  }
  const penultimate = 1 << (ranks - 2);
  const tables = tablesFor(ranks);
  function test(domains) {
    const pairs = records.filter(({gate}) => gate.every(edge => domains[edge] === penultimate))
      .map(({pair}) => pair);
    if (pairs.length < 2) return {ok: true, changed: false};
    const supported = Array(serial).fill(0);
    let choices = 0;
    for (const images of tables) {
      if (!pairs.every(([a, b]) => (domains[a] & images[domains[b]]) !== 0)) continue;
      choices++;
      for (const [a, b] of pairs) {
        supported[a] |= domains[a] & images[domains[b]];
        supported[b] |= domains[b] & images[domains[a]];
      }
    }
    if (!choices) return {ok: false, rule: 'trapezoid-product'};
    let changed = false;
    const active = new Set(pairs.flat());
    for (const edge of active) {
      const next = domains[edge] & supported[edge];
      if (!next) return {ok: false, rule: 'trapezoid-product'};
      if (next !== domains[edge]) { domains[edge] = next; changed = true; }
    }
    return {ok: true, changed};
  }
  return {records, test};
}

module.exports = {trapezoidProducts};
