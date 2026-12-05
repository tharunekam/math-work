"use strict";

const fs = typeof require === "undefined" ? null : require("node:fs");

function samplePrefixes(count, randomState, excluded, seedLength = 10) {
  const forbidden = new Set(excluded.map(s => s.join(",")));
  const seen = new Set();
  const seeds = [];
  function unit() {
    randomState ^= randomState << 13;
    randomState ^= randomState >>> 17;
    randomState ^= randomState << 5;
    return (randomState >>> 0) / 4294967296;
  }
  let attempts = 0;
  while (seeds.length < count) {
    attempts++;
    const row = [0], pairs = [0], triples = new Set([0]);
    let complete = true;
    for (let rank = 2; rank <= seedLength; rank++) {
      const candidates = [];
      const cap = Math.floor(0.875 * rank ** 3);
      for (let x = row[row.length - 1] + 1; x <= cap; x++) {
        if (pairs.some(t => triples.has(x + t))) continue;
        if (row.some(t => triples.has(2 * x + t))) continue;
        candidates.push(x);
      }
      if (candidates.length === 0) { complete = false; break; }
      const smooth = unit() * 0.45 + unit() * 0.55;
      const quantile = unit() < 0.18 ? unit() : smooth ** 1.5;
      const x = candidates[Math.floor(candidates.length * quantile)];
      for (const t of pairs) triples.add(x + t);
      for (const a of row) triples.add(2 * x + a);
      triples.add(3 * x);
      for (const a of row) pairs.push(x + a);
      pairs.push(2 * x);
      row.push(x);
      if (rank === 8 && forbidden.has(row.join(","))) { complete = false; break; }
    }
    const key = row.join(",");
    if (complete && !seen.has(key)) { seen.add(key); seeds.push(row); }
  }
  return {seeds, attempts, final_random_state: randomState >>> 0};
}

if (typeof require !== "undefined" && require.main === module) {
  const [count, state, outputPath, excludesPath] = process.argv.slice(2);
  const excluded = JSON.parse(fs.readFileSync(excludesPath, "utf8"));
  const result = samplePrefixes(Number(count), Number(state), excluded);
  fs.writeFileSync(outputPath, JSON.stringify(result, null, 2) + "\n");
}
