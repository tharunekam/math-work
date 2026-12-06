"use strict";

// A word contains the signs of its positive indices, with constant coefficient one.
function product(words, horizon, omit = -1) {
  let coefficients = Array(horizon + 1).fill(0);
  coefficients[0] = 1;
  for (let i = 0; i < words.length; ++i) {
    if (i === omit) continue;
    const next = coefficients.slice(), weight = i + 1;
    for (let j = 1; j <= words[i].length && j * weight <= horizon; ++j) {
      const sign = words[i][j - 1] === "+" ? 1 : -1;
      for (let d = j * weight; d <= horizon; ++d) {
        next[d] += sign * coefficients[d - j * weight];
        if (!Number.isSafeInteger(next[d])) throw Error("integer overflow");
      }
    }
    coefficients = next;
  }
  return coefficients;
}
function checkBigInt(words, horizon) {
  let a = [1n, ...Array(horizon).fill(0n)];
  for (let w = 1; w <= 9; ++w) {
    const b = a.slice();
    if (words[w - 1].length < Math.floor(horizon / w)) throw Error("incomplete row");
    for (let d = w; d <= horizon; d += w) {
      const sign = words[w - 1][d / w - 1];
      if (sign !== "+" && sign !== "-") throw Error("invalid sign");
      for (let k = d; k <= horizon; ++k) b[k] += (sign === "+" ? 1n : -1n) * a[k - d];
    }
    a = b;
  }
  return a.map(v => {
    if (v < -1n || v > 1n) throw Error("nonflat product");
    return Number(v);
  });
}
function enumerateTail(rows, fixed, horizon, nodeLimit = Infinity, keep = 16, stopAfter = Infinity) {
  if (2 * (fixed + 1) <= horizon) throw Error("tail is nonlinear");
  const input = rows.map((s, i) => s.slice(0, Math.floor(fixed / (i + 1))));
  if (input.some((s, i) => s.length !== Math.floor(fixed / (i + 1)))) throw Error("short prefix");
  const residual = product(input, horizon);
  if (residual.slice(0, fixed + 1).some(v => Math.abs(v) > 1)) throw Error("bad prefix");
  const co = input.map((s, i) => product(input, horizon - fixed - 1, i));
  const options = [], bounds = Array.from({length: horizon + 2}, () => new Int32Array(horizon + 1));
  for (let d = horizon; d > fixed; --d) {
    const active = input.map((_, i) => i).filter(i => d % (i + 1) === 0);
    bounds[d].set(bounds[d + 1]);
    for (const i of active) for (let k = d; k <= horizon; ++k) bounds[d][k] += Math.abs(co[i][k - d]);
    const masks = [];
    for (let mask = 0; mask < 1 << active.length; ++mask) {
      const delta = new Int32Array(horizon - d + 1);
      for (let t = 0; t < active.length; ++t) {
        const i = active[t], sign = (mask >> t) & 1 ? 1 : -1;
        for (let k = 0; k < delta.length; ++k) delta[k] += sign * co[i][k];
      }
      masks.push({mask, delta});
    }
    options[d] = {active, masks};
  }
  let nodes = 0, solutions = 0, maxDepth = fixed;
  const retained = [], path = new Uint16Array(horizon + 1);
  function dfs(d) {
    if (++nodes > nodeLimit || solutions >= stopAfter) return;
    maxDepth = Math.max(d - 1, maxDepth);
    if (d > horizon) {
      ++solutions;
      if (retained.length < keep) {
        const rows = input.slice();
        for (let u = fixed + 1; u <= horizon; ++u)
          for (let j = 0; j < options[u].active.length; ++j)
            rows[options[u].active[j]] += (path[u] >> j) & 1 ? "+" : "-";
        retained.push({rows, coefficients: checkBigInt(rows, horizon)});
      }
      return;
    }
    for (const {mask, delta} of options[d].masks) {
      if (Math.abs(residual[d] + delta[0]) > 1) continue;
      let admissible = true;
      for (let k = d + 1; k <= horizon; ++k) {
        if (Math.abs(residual[k] + delta[k - d]) > bounds[d + 1][k] + 1) { admissible = false; break; }
      }
      if (!admissible) continue;
      for (let k = d + 1; k <= horizon; ++k) residual[k] += delta[k - d];
      path[d] = mask;
      dfs(d + 1);
      for (let k = d + 1; k <= horizon; ++k) residual[k] -= delta[k - d];
      if (nodes > nodeLimit || solutions >= stopAfter) break;
    }
  }
  dfs(fixed + 1);
  return {nodes, solutions, maxDepth, exhausted: nodes <= nodeLimit && solutions < stopAfter, retained};
}
if (typeof module !== "undefined") module.exports = {product,checkBigInt,enumerateTail};
