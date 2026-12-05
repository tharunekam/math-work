#!/usr/bin/env node
import {readFileSync} from 'node:fs';

function auditExtensions(rows, candidates) {
  return rows.map((row, i) => {
    const next = candidates[i];
    const oldTriples = new Set();
    const oldPairs = [];
    for (let a = 0; a < row.length; a++) {
      for (let b = a; b < row.length; b++) {
        oldPairs.push(row[a] + row[b]);
        for (let c = b; c < row.length; c++) oldTriples.add(row[a] + row[b] + row[c]);
      }
    }
    let minimum = Infinity;
    let maximum = 0;
    for (let x = row.at(-1) + 1; x < next; x++) {
      const count = oldPairs.filter(pair => oldTriples.has(x + pair)).length;
      if (count === 0) throw new Error("no one-copy exclusion at " + x);
      minimum = Math.min(minimum, count);
      maximum = Math.max(maximum, count);
    }
    const larger = [...row, next];
    const sums = new Set();
    for (let a = 0; a < larger.length; a++) {
      for (let b = a; b < larger.length; b++) {
        for (let c = b; c < larger.length; c++) {
          const sum = larger[a] + larger[b] + larger[c];
          if (sums.has(sum)) throw new Error("infeasible claimed extension at " + sum);
          sums.add(sum);
        }
      }
    }
    return {row, least_extension: next, excluded_values: next - row.at(-1) - 1,
            minimum_one_copy_witnesses: minimum, maximum_one_copy_witnesses: maximum,
            extended_distinct_triple_sums: sums.size};
  });
}

const file = new URL('./rank12-low-price-spectrum.json', import.meta.url);
const rows = JSON.parse(readFileSync(file, 'utf8')).price_levels.map(level => level.row);
console.log(JSON.stringify(auditExtensions(rows, [1573,1589,1484]), null, 2));
