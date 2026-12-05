"use strict";

function admissible(row) {
  const values = new Set();
  for (let i = 0; i < row.length; i++) {
    for (let j = i; j < row.length; j++) {
      for (let k = j; k < row.length; k++) {
        const sum = row[i] + row[j] + row[k];
        if (values.has(sum)) return false;
        values.add(sum);
      }
    }
  }
  return true;
}

function choices(row, price) {
  const rank = row.length + 1;
  const high = Math.floor((price[0] * rank ** 3 - 1) / price[1]);
  const result = [];
  for (let x = row[row.length - 1] + 1; x <= high; x++) {
    if (admissible(row.concat(x))) result.push(x);
  }
  return result;
}

async function sweepSeven(config, previous, search, verify, checkpoint) {
  const state = previous || {
    seven: config.seven, initial: config.initial, eligible_eighth: choices(config.seven, config.initial.price),
    completed_eighth: [], progress: null, best: config.initial, visited: 0, complete: false
  };
  const eligible = state.eligible_eighth.slice().sort((a,b) =>
    Math.abs(a - config.previouslyClosed) - Math.abs(b - config.previouslyClosed) || a - b);
  let lastCheckpoint = Date.now();
  for (const eighth of eligible) {
    if (state.completed_eighth.some(entry => entry.eighth === eighth)) continue;
    if (eighth === config.previouslyClosed) {
      state.completed_eighth.push({eighth, reused: config.previousReceipt, visited: 0});
      continue;
    }
    const row = config.seven.concat(eighth);
    if (!state.progress) {
      state.progress = {eighth, initial: state.best.price, eligible_ninth: choices(row, state.best.price), results: [], visited: 0};
    }
    if (state.progress.eighth !== eighth) throw new Error("incompatible resume cursor");
    const part = state.progress;
    for (const ninth of part.eligible_ninth) {
      if (part.results.some(record => record.ninth === ninth)) continue;
      const initial = state.best.price.slice(), seed = row.concat(ninth);
      const result = search(seed, initial[0], initial[1], 18);
      const entry = {ninth, initial, price: result.best_price, visited: result.visited};
      part.visited += result.visited;
      state.visited += result.visited;
      if (result.best) {
        const witness = verify(result.best, 18);
        if (witness.price[0] * initial[1] >= initial[0] * witness.price[1]) throw new Error("non-improving witness");
        entry.witness = witness;
        state.best = witness;
      }
      part.results.push(entry);
      if (result.best || Date.now() - lastCheckpoint > 7 * 60 * 1000) {
        await checkpoint(state, result.best ? "improve the global upper" : "record ninth-site closures");
        lastCheckpoint = Date.now();
      }
      await new Promise(resolve => setTimeout(resolve, 1));
    }
    state.completed_eighth.push({...part, final: state.best.price});
    state.progress = null;
    await checkpoint(state, "close an eighth-site subtree");
    lastCheckpoint = Date.now();
  }
  state.complete = true;
  await checkpoint(state, "complete the seven-site subtree");
  return state;
}

if (typeof require !== "undefined" && require.main === module) {
  const fs = require("node:fs"), vm = require("node:vm");
  const [configPath, statePath] = process.argv.slice(2);
  const config = JSON.parse(fs.readFileSync(configPath, "utf8"));
  const state = fs.existsSync(statePath) ? JSON.parse(fs.readFileSync(statePath, "utf8")) : null;
  const fn = (path,name) => vm.runInNewContext(fs.readFileSync(path,"utf8") + "\n;" + name);
  sweepSeven(config, state, fn("depth17_prefix_search.js","rank17PrefixSearch"),
    fn("depth17_check_witness.js","verify"), async snapshot => {
      fs.writeFileSync(statePath + ".tmp", JSON.stringify(snapshot, null, 2) + "\n");
      fs.renameSync(statePath + ".tmp", statePath);
    }).catch(error => { console.error(error); process.exitCode = 1; });
}
