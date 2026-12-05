"use strict";

function audit(limit) {
  if (!Number.isInteger(limit) || limit < 0 || limit > 40) {
    throw new Error("use an integer endpoint in [0,40]");
  }
  let subsets = 0, maxRank = 0, maxFibre = 0, maxShift = 0;
  let signedExample = null, shiftExample = null;
  const rankCounts = Array(limit + 2).fill(0);

  function visit(row, pairLabels, properTripleLabels) {
    subsets++;
    const n = row.length;
    rankCounts[n]++;
    maxRank = Math.max(maxRank, n);
    const fibres = new Map();
    const restrictedPairs = [];
    for (let c = 0; c < n; c++) {
      for (let d = c + 1; d < n; d++) {
        const pair = row[c] + row[d];
        restrictedPairs.push(pair);
        for (let b = 0; b < n; b++) {
          if (b === c || b === d) continue;
          const label = row[b] - pair;
          const values = fibres.get(label) || [];
          values.push([row[b], row[c], row[d]]);
          fibres.set(label, values);
          if (values.length > 3) throw new Error("signed fibre exceeds three");
          if (values.length > maxFibre) {
            maxFibre = values.length;
            signedExample = {row: row.slice(), label, rows: values.slice()};
          }
        }
      }
    }
    const shifts = new Map();
    for (const left of restrictedPairs) {
      for (const right of restrictedPairs) {
        if (left === right) continue;
        const shift = left - right;
        const count = (shifts.get(shift) || 0) + 1;
        shifts.set(shift, count);
        if (count > 8 * n) throw new Error("restricted-pair shift exceeds 8n");
        if (count > maxShift) {
          maxShift = count;
          shiftExample = {row: row.slice(), shift, count};
        }
      }
    }
    const first = n === 0 ? 0 : row[n - 1] + 1;
    for (let x = first; x <= limit; x++) {
      const newPairs = row.map(y => y + x).concat(2 * x);
      if (newPairs.some(t => pairLabels.has(t))) continue;
      const newTriples = restrictedPairs.map(t => t + x);
      if (newTriples.some(t => properTripleLabels.has(t))) continue;
      const nextPairs = new Set(pairLabels);
      const nextTriples = new Set(properTripleLabels);
      for (const t of newPairs) nextPairs.add(t);
      for (const t of newTriples) nextTriples.add(t);
      visit(row.concat(x), nextPairs, nextTriples);
    }
  }

  visit([], new Set(), new Set());
  return {limit, subsets, maxRank, rankCounts: rankCounts.slice(0, maxRank + 1),
    maxFibre, signedExample, maxShift, shiftExample};
}

if (typeof require !== "undefined" && require.main === module) {
  console.log(JSON.stringify(audit(Number(process.argv[2] || 24)), null, 2));
}
