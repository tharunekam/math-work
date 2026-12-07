"use strict";
const expected = require("./nonterminal-depths.json");

// Unique factorization of p+1 determines its ordinary parents.
// Restrictions from the parent state are checked before forming each tree.
// Prime labels in the independent verification are the already saturated
// global candidate catalogue. The original catalogue and proper-divisor
// saturation checks are reproducible with verify-closed.cjs.
function checkAllMinima(globalRows, item) {
  const {root, primeCeiling, minima} = item;
  const nBits = item.origins.length, limit = 2 ** nBits - 1;
  const nodes = new Map(), masks = new Map();
  function boundRatio(w) {
    return w.reduce(([a,b], p) => [a * BigInt(p + 1), b * BigInt(p)], [1n,1n]);
  }
  for (const p of root.X) nodes.set(p, {bits: 2 ** item.origins.indexOf(p), word: []});
  for (const [p,k,j,parents] of globalRows) {
    if (p > primeCeiling) break;
    if (p <= root.b || j !== 0 || parents.some(q => !nodes.has(q))) continue;
    const trace = parents.flatMap(q => nodes.get(q).word);
    const bits = parents.map(q => nodes.get(q).bits);
    let used = 0;
    if (bits.some(m => { const conflict = (used & m) !== 0; used |= m; return conflict; })) continue;
    if (!parents.length) {
      const index = item.origins.indexOf(p);
      if (index < 0) throw Error("Missing origin " + p);
      used = 2 ** index;
    }
    if (2n ** BigInt(k) * parents.reduce((a, q) => a * BigInt(q), 1n) !== BigInt(p + 1)) {
      throw Error("Bad literal recipe at " + p);
    }
    trace.push(p);
    if (new Set(trace).size !== trace.length) throw Error("Repeated prime in independent tree");
    nodes.set(p,{bits:used,word:trace});
    const [a,b] = boundRatio(trace), key = used + "/" + trace.length, old = masks.get(key);
    if (!old || old.a*b > a*old.b) masks.set(key,{bits:used,n:trace.length,a,b});
  }
  if (nodes.size - root.X.length !== item.reachable) throw Error("Induced catalogue mismatch");
  // Forward 0/1 knapsack by inserted tree, without picking a distinguished
  // unused origin. A tree's source masks omit all its bits, so in-place
  // target writes do not alter any source for the current update.
  const best = Array.from({length:limit+1}, () => []);
  best[0][0] = [1n,1n];
  for (const {bits,n,a,b} of masks.values()) {
    const available = limit ^ bits;
    for (let m = available; ; m = (m-1) & available) {
      for (let i = 0; i < best[m].length; i++) {
        if (!best[m][i]) continue;
        const [u,v] = best[m][i], old = best[m | bits][i+n], num = a * u, den = b * v;
        if (!old || num*old[1] < old[0]*den) best[m | bits][i+n] = [num,den];
      }
      if (m === 0) break;
    }
  }
  const all = [];
  for (const row of best) {
    for (let i = 0; i < row.length; i++) {
      if (!row[i]) continue;
      const [u,v] = row[i];
      if (!all[i] || u*all[i][1] < all[i][0]*v) all[i] = [u,v];
    }
  }
  if (all.length !== minima.length) throw Error("Length discrepancy");
  for (let n=0; n<all.length; n++) {
    if (all[n][0]*BigInt(minima[n].den) !== all[n][1]*BigInt(minima[n].num)) {
      throw Error("Unequal exact optimum at length " + n);
    }
  }
  return {prime:root.b, reachable:nodes.size-root.X.length, checkedLengths:all.length,
    forestClasses:masks.size, maxArithmetic:all.length-1, maxNonterminal:item.nonterminalMaximum};
}

if (require.main === module) {
  const {generateForest} = require("./sharp-full-depth.cjs");
  const graph = generateForest(expected[0].primeCeiling);
  const rows = [...graph.nodes].map(([p,t]) => [p,t.k,t.j,t.parents]);
  process.stdout.write(JSON.stringify(expected.map(x => checkAllMinima(rows,x)),null,2)+"\n");
}
module.exports = {checkAllMinima};
