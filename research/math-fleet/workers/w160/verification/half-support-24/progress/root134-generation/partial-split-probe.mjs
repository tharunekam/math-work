// On a difficult cell, retain a candidate split only after both closed children pass checkLeaf.
export function partialSplitProbe(points, path, edges, donors, transferCell, policySearch, checkLeaf, limit = 6) {
  const half = 7680, bound = 9437184;
  function minimum(vertex) {
    let best = Infinity;
    const support = vertex.reduce((mask, v, i) => v ? mask | (1 << i) : mask, 0);
    for (let mask = support;; mask = (mask - 1) & support) {
      const selected = vertex.map((x, i) => (mask >> i) & 1 ? x : 0);
      const remaining = half - selected.reduce((a, b) => a + b, 0);
      if (remaining >= 0) {
        for (let j = 0; j < vertex.length; j++) {
          if (((mask >> j) & 1) || remaining > vertex[j]) continue;
          selected[j] = remaining;
          let cost = 0;
          for (const [u, v] of edges) cost += 2 * selected[u] * selected[v];
          best = Math.min(best, cost);
          selected[j] = 0;
        }
      }
      if (mask === 0) return best;
    }
  }
  const mins = points.map(minimum), choices = [];
  for (let i = 0; i < points.length; i++) {
    for (let j = i + 1; j < points.length; j++) {
      const x = points[i], y = points[j], mid = x.map((v, k) => (v + y[k]) / 2);
      if (!mid.every(Number.isSafeInteger)) continue;
      const length = x.reduce((s, v, k) => s + Math.abs(v - y[k]), 0);
      if (!length) continue;
      const middle = minimum(mid), drop = mins[i] + mins[j] - 2 * middle;
      const loosened = Number(mins[i] === bound && mins[j] === bound && middle < bound);
      choices.push({ i, j, mid, length, drop, loosened });
    }
  }
  choices.sort((a, b) => b.loosened - a.loosened || b.drop - a.drop || b.length - a.length);
  let firstSingle = null;
  for (const { i, j, mid } of choices.slice(0, limit)) {
    const left = points.slice(), right = points.slice(); left[j] = mid; right[i] = mid;
    const l = transferCell(left, path + "0", edges, donors, policySearch, checkLeaf, 3);
    const rightDonors = l ? donors.concat([{points: left, codes: l.map(row => row[1])}]) : donors;
    const r = transferCell(right, path + "1", edges, rightDonors, policySearch, checkLeaf, 3);
    if (l || r) {
      const subtree = { edge:[i,j], children:[l ? {policies:l} : {pending:true}, r ? {policies:r} : {pending:true}] };
      if (l && r) return subtree;
      if (!firstSingle) firstSingle = subtree;
    }
  }
  return firstSingle;
}
