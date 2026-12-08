"use strict";
const fs = require("node:fs");
const {readPhysicalCatalogue} = require("../../verify.cjs");
const catalogue = readPhysicalCatalogue(fs.readFileSync(process.argv[2], "utf8"));
const counts = {cores: 0, keys: catalogue.keys.length, known_row_queries: 0,
  known_row_old_comparisons: 0, available_queries: 0, available_old_comparisons: 0,
  available_selected: 0, baseline_available_scans_per_word: 1};
for (const entry of catalogue.banks.flat()) {
  counts.cores++;
  const word = BigInt(entry.word);
  const left = Array.from({length:45}, (_, x) => x).filter(x => !!(word & (1n << BigInt(x))));
  function present(site, purpose) {
    const index = left.indexOf(site);
    const bit = site < 45 && !!(word & (1n << BigInt(site)));
    if ((index !== -1) !== bit) throw Error("different answer at " + entry.word + "/" + site);
    counts[purpose + "_queries"]++;
    counts[purpose + "_old_comparisons"] += index === -1 ? left.length : index + 1;
    return bit;
  }
  for (const key of catalogue.keys) {
    const a = key % 90, d = Math.floor(key/90) + 1;
    const points = [a, a+d, a+2*d, a+3*d];
    if (points[3] < 90) points.filter(x => x < 45).every(x => present(x, "known_row"));
  }
  for (let i = 45; i < 90; i++) {
    let free = true;
    for (let d = 1; 3*d <= i; d++) {
      if ([1,2,3].every(k => present(i-k*d, "available"))) {free = false; break;}
    }
    if (free) counts.available_selected++;
  }
}
console.log(JSON.stringify(counts, null, 2));
