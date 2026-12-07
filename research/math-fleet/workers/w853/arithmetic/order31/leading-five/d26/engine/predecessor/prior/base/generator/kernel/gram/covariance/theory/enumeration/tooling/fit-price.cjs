"use strict";

function fitAndCertify(stock, checker, assign, n, prefix, rounds = 35) {
  if (!Number.isSafeInteger(n) || n < 2 || !Number.isSafeInteger(rounds) || rounds < 1)
    throw Error("invalid order or iteration count");
  if (!Array.isArray(prefix) || new Set(prefix).size !== prefix.length ||
      prefix.some(d => !Number.isInteger(d) || d < 1 || d >= n))
    throw Error("invalid fixed prefix");

  const row = stock.energy.find(r => r.n === n);
  if (!row || !Number.isSafeInteger(row.finalThreshold) || row.finalThreshold < 1)
    throw Error("missing positive energy threshold");
  const threshold = row.finalThreshold;
  const upper = threshold - 1;
  const budget = upper - upper % 2;
  const placed = Array(n).fill(0);
  prefix.forEach((d, i) => placed[d] = i + 1);
  const free = Array.from({length: n - 1}, (_, i) => i + 1).filter(d => !placed[d]);
  const labels = free.map((_, i) => prefix.length + i + 1);
  const fixedEnergy = prefix.reduce((value, d, i) => value + (d - i - 1) ** 2, 0);
  const minEnergy = free.reduce((value, d, i) => value + (d - labels[i]) ** 2, fixedEnergy);
  if (minEnergy > budget) return {n, prefix, threshold, minEnergy, energy: true};

  function vertex(cost, mu) {
    const matrix = free.map(d => labels.map(k => cost[d][k] + mu * (d - k) ** 2));
    const answer = assign(matrix);
    const energy = answer.words.reduce((value, j, i) =>
      value + (free[i] - labels[j]) ** 2, fixedEnergy);
    return {...answer, energy};
  }

  function feasibleLogLabels(weight) {
    const cost = weight.map(w => Array.from({length: n}, (_, k) => k ? w * Math.log(k) : 0));
    let highEnergy = vertex(cost, 0);
    const asLogs = v => v.words.map(j => Math.log(labels[j]));
    if (highEnergy.energy <= budget) return asLogs(highEnergy);
    let lo = 0, hi = 1, lowEnergy = vertex(cost, hi);
    while (lowEnergy.energy > budget) {
      hi *= 2;
      if (hi > 1024) throw Error("energy bracket not found");
      lowEnergy = vertex(cost, hi);
    }
    for (let i = 0; i < 18; i++) {
      const mid = (lo + hi) / 2, trial = vertex(cost, mid);
      if (trial.energy > budget) {lo = mid; highEnergy = trial;}
      else {hi = mid; lowEnergy = trial;}
    }
    const share = (budget - lowEnergy.energy) / (highEnergy.energy - lowEnergy.energy);
    const low = asLogs(lowEnergy), high = asLogs(highEnergy);
    return low.map((v, j) => (1 - share) * v + share * high[j]);
  }

  // This continuous fit only proposes integers for the original checker.
  const x = placed.map(v => v ? Math.log(v) : 0);
  free.forEach((d, j) => x[d] = Math.log(labels[j]));
  let scale = Array(n).fill(1 / n);
  for (let t = 0; t < rounds; t++) {
    const f = x.map((v, d) => d ? Math.exp(v) : 0);
    for (let h = 0; h < 10; h++) {
      scale = scale.map((v, i) => {
        let sum = 0;
        for (let j = 0; j < n; j++) sum += scale[j] * f[Math.abs(i - j)];
        return Math.sqrt(v / sum);
      });
    }
    const weight = f.map((v, d) => {
      let sum = 0;
      for (let i = 0; i < n - d; i++) sum += scale[i] * scale[i + d];
      return 2 * v * sum;
    });
    const y = feasibleLogLabels(weight), step = 2 / (t + 3);
    free.forEach((d, j) => x[d] += step * (y[j] - x[d]));
  }

  const profile = x.map((v, d) => d ? Math.round(4096 * Math.exp(v)) : 0);
  const weights = stock.get("./four-block-certificate").columnWeights(profile);
  const price = checker.prices(profile, weights);
  const cost = price.cost.map(c => c.map(Number));
  const base = Number(price.base);
  if (!Number.isSafeInteger(base) || !cost.flat().every(Number.isSafeInteger))
    throw Error("candidate prices exceed the integer range");
  const fixed = prefix.reduce((v, d, i) => v + cost[d][i + 1], base);
  let best;
  function trial(mu) {
    const v = vertex(cost, mu);
    const score = fixed + mu * (fixedEnergy - upper) +
      v.rows.reduce((s, a) => s + a, 0) + v.cols.reduce((s, b) => s + b, 0);
    if (!Number.isSafeInteger(score) || !v.rows.every(Number.isSafeInteger) ||
        !v.cols.every(Number.isSafeInteger)) throw Error("candidate dual exceeds integer range");
    if (!best || score > best.score) best = {mu, score, rows: v.rows, cols: v.cols};
    return v.energy;
  }
  if (trial(0) > upper) {
    let lo = 0, hi = 1;
    while (hi < 100000000 && trial(hi) > upper) {lo = hi; hi *= 2;}
    trial(hi);
    while (hi - lo > 1) {
      const mid = Math.floor((lo + hi) / 2);
      if (trial(mid) > upper) lo = mid;
      else hi = mid;
    }
  }
  const dual = {mu: String(best.mu), dual_rows: best.rows.map(String),
    dual_columns: best.cols.map(String), value: String(best.score)};
  const witness = {prefix, profile, weights, dual};
  return {n, threshold, budget, rounds, witness, receipt: best.score > 0 ? checker.check(witness) : null};
}
module.exports = {fitAndCertify};

if (require.main === module) {
  const fs = require("node:fs"), path = require("node:path");
  const inputs = {...require("./stock-inputs.json"),
    "energy-dual-check.js": fs.readFileSync(path.join(__dirname, "energy-dual-check.js"), "utf8")};
  const stock = require("./loader")(inputs), assign = require("./energy-dual").assign;
  console.log(JSON.stringify(fitAndCertify(stock, stock.get("./energy-dual-check"), assign,
    Number(process.argv[2]), JSON.parse(process.argv[3]), Number(process.argv[4] || 35))));
}
