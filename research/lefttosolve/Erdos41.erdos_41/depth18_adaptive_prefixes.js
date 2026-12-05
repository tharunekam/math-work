"use strict";

async function adaptiveSearch(options, strictSearch, checkWitness, onCheckpoint) {
  const excluded = new Set(options.excluded.map(row => row.join(",")));
  const seen = new Set(options.previouslyTested.map(row => row.join(",")));
  let rng = options.randomState >>> 0;
  function unit() {
    rng ^= rng << 13; rng ^= rng >>> 17; rng ^= rng << 5;
    return (rng >>> 0) / 4294967296;
  }

  function create(parent) {
    const cut = parent ? 3 + Math.floor(unit() * 7) : 1;
    const row = [0], pairs = [0], triples = new Set([0]);
    for (let rank = 2; rank <= 10; rank++) {
      let x;
      if (parent && rank <= cut) {
        x = parent[rank - 1];
      } else {
        const valid = [];
        const cap = Math.floor(0.873 * rank ** 3);
        for (let v = row[row.length - 1] + 1; v <= cap; v++) {
          if (!pairs.some(t => triples.has(v + t)) &&
              !row.some(t => triples.has(2 * v + t))) valid.push(v);
        }
        if (!valid.length) return null;
        if (parent && unit() < 0.55) {
          const current = parent[rank - 1];
          const jitter = (unit() - unit()) * cap * (0.01 + 0.3 * unit());
          const target = Math.max(row[row.length - 1] + 1, current + jitter);
          let nearest = 0;
          for (let j = 1; j < valid.length; j++) {
            if (Math.abs(valid[j] - target) < Math.abs(valid[nearest] - target)) nearest = j;
          }
          x = valid[nearest];
        } else {
          const quantile = unit() < 0.2 ? unit() : ((unit() + unit()) / 2) ** (1.5 + 1.3 * unit());
          x = valid[Math.floor(valid.length * quantile)];
        }
      }
      for (const p of pairs) triples.add(x + p);
      for (const a of row) triples.add(2 * x + a);
      triples.add(3 * x);
      for (const a of row) pairs.push(x + a);
      pairs.push(2 * x);
      row.push(x);
      if (rank === 8 && excluded.has(row.join(","))) return null;
    }
    if (seen.has(row.join(","))) return null;
    seen.add(row.join(","));
    return row;
  }

  function compare(a, b) {
    if (a.explorationPrice && b.explorationPrice) {
      const delta = a.explorationPrice[0] * b.explorationPrice[1] - b.explorationPrice[0] * a.explorationPrice[1];
      if (delta !== 0) return delta;
    }
    for (let j = 6; j >= 0; j--) {
      if (a.deep[j] !== b.deep[j]) return b.deep[j] - a.deep[j];
    }
    const left = a.seed.join(","), right = b.seed.join(",");
    return left < right ? -1 : left > right ? 1 : 0;
  }

  let best = options.initialWitness;
  const reports = [], improvements = [];
  let parents = options.initialParents || [], visited = 0;
  for (let generation = 0; generation < options.generations; generation++) {
    const records = [], depthTotals = Array(19).fill(0);
    let rollingHash = 2166136261, attempts = 0;
    while (records.length < options.batchSize) {
      attempts++;
      const parent = parents.length && unit() < 0.87 ? parents[Math.floor(unit() * parents.length)].seed : null;
      const seed = create(parent);
      if (!seed) continue;
      const initial = best.price.slice();
      const bound = options.explorationPrice || initial;
      const result = strictSearch(seed, bound[0], bound[1], 18);
      visited += result.visited;
      for (let j = 0; j <= 18; j++) depthTotals[j] += result.by_depth[j];
      const trace = seed.concat(result.visited, result.best_price).join(",") + ";";
      for (let j = 0; j < trace.length; j++) rollingHash = Math.imul(rollingHash ^ trace.charCodeAt(j), 16777619) >>> 0;
      const observation = {seed, deep: result.by_depth.slice(11,18), visited: result.visited};
      if (options.explorationPrice) observation.explorationPrice = result.best_price;
      records.push(observation);
      if (result.best && result.best_price[0] * initial[1] < initial[0] * result.best_price[1]) {
        best = checkWitness(result.best, 18);
        improvements.push({generation, sample: records.length, initial, seed, ...best});
        await onCheckpoint({options, reports, improvements, best, visited, partialGeneration: generation, partialSamples: records.length});
      }
      if (records.length % 16 === 0) await new Promise(resolve => setTimeout(resolve, 0));
    }
    records.sort(compare);
    const prefixCounts = new Map();
    parents = records.filter(item => {
      const key = item.seed.slice(0, 7).join(",");
      const used = prefixCounts.get(key) || 0;
      if (used >= 4) return false;
      prefixCounts.set(key, used + 1);
      return true;
    }).slice(0, 32);
    reports.push({generation, attempts, count: records.length, rollingHashFNV1a: rollingHash,
      rankCounts: depthTotals, selectedParents: parents});
    await onCheckpoint({options, reports, improvements, best, visited, partialGeneration: null});
  }
  return {best, visited, reports, improvements};
}

if (typeof require !== "undefined" && require.main === module) {
  const fs = require("node:fs"), vm = require("node:vm");
  const options = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
  const out = process.argv[3];
  const loadFunction = (file, name) => vm.runInNewContext(fs.readFileSync(file, "utf8") + "\n;" + name);
  adaptiveSearch(options, loadFunction("depth17_prefix_search.js", "rank17PrefixSearch"),
    loadFunction("depth17_check_witness.js", "verify"),
    async report => { fs.writeFileSync(out, JSON.stringify(report, null, 2) + "\n"); }
  ).catch(error => { console.error(error); process.exitCode = 1; });
}
