'use strict';
module.exports = function rankParity(projectedRows, priorFacts, targetRed, nodeLimit, options = {}) {
  const cellCount = 139;
  // Reverse the odd-DIMACS half so the long forced-blue tail is examined first.
  const local = literal => cellCount - 1 - (Math.abs(literal) - 1) / 2;
  const prescribedBlue = new Uint8Array(cellCount);
  for (const literal of priorFacts) {
    if (literal < 0 && Math.abs(literal) % 2 === 1) prescribedBlue[local(literal)] = 1;
  }
  const prescribedRed = priorFacts.filter(l => l > 0 && l % 2 === 1).map(local);
  const required = [...new Set(prescribedRed)].sort((a, b) => a - b);
  const ascending = (a, b) => a - b;
  const positive = projectedRows.filter(r => r.row[0] > 0).map(r => r.row.map(local).sort(ascending));
  positive.push(...required.map(x => [x]));
  const negative = projectedRows.filter(r => r.row[0] < 0).map(r => r.row.map(local).sort(ascending));
  const membership = Array.from({length: cellCount}, () => []);
  const last = new Int16Array(positive.length);
  const due = new Int16Array(cellCount + 1);
  const hits = new Int16Array(positive.length);
  let missing = positive.length;
  for (let i = 0; i < positive.length; i++) {
    for (const x of positive[i]) membership[x].push(i);
    last[i] = positive[i][positive[i].length - 1];
    due[last[i]]++;
  }
  const pairExclusions = Array.from({length: cellCount}, () => []);
  const tripleExclusions = Array.from({length: cellCount * cellCount}, () => []);
  for (const row of negative) {
    if (row.length === 2) pairExclusions[row[0]].push(row[1]);
    else if (row.length === 3) tripleExclusions[row[0] * cellCount + row[1]].push(row[2]);
    else throw Error('unexpected projected negative clause width');
  }
  const blocked = new Int16Array(cellCount);
  const chosen = new Int16Array(targetRed);
  const profiles = [];
  let nodes = 0;
  let stopped = false;
  // Every 17 consecutive cells contain a red. Concatenated disjoint windows
  // give the other entries. The strength at width 69 is separately kernel-proved.
  const bounds = [[1,17], [2,34], [3,51], [4,68]];
  if (options.window69) bounds.push([5,69], [6,86], [7,103], [8,120]);
  if (options.affine) {
    // These are lower bounds for each contiguous interval of the indicated
    // length in the sampled 139-cell coloring; the exact kernel sources are
    // Three62.interval and Green17Affine138.six and .eight.
    bounds.push([4,62], [6,85], [8,102], [9,119], [10,136]);
  }

  function visit(previous, rank, firstDue, requiredIndex) {
    if (stopped) return;
    if (++nodes > nodeLimit) {
      stopped = true;
      return;
    }
    if (rank === targetRed) {
      if (missing === 0 && requiredIndex === required.length) {
        profiles.push(Array.from(chosen, x => 2 * (138 - x) + 1).sort(ascending));
      }
      return;
    }
    while (firstDue < cellCount && due[firstDue] === 0) firstDue++;
    let low = Math.max(previous + 1, cellCount - 17 * (targetRed - rank));
    let high = Math.min(cellCount - 1, previous + 17, firstDue);
    if (requiredIndex < required.length) high = Math.min(high, required[requiredIndex]);
    for (const [reds, width] of bounds) {
      const earlier = rank - reds;
      if (earlier >= -1) high = Math.min(high, (earlier === -1 ? -1 : chosen[earlier]) + width);
      if (targetRed - rank === reds) low = Math.max(low, cellCount - width);
    }
    if (options.prefix && rank < options.prefix.length) {
      low = Math.max(low, options.prefix[rank]);
      high = Math.min(high, options.prefix[rank]);
    }
    for (let x = low; x <= high && !stopped; x++) {
      if (prescribedBlue[x] || blocked[x]) continue;
      for (const row of membership[x]) {
        if (!hits[row]++) { due[last[row]]--; missing--; }
      }
      for (const next of pairExclusions[x]) blocked[next]++;
      for (let i = 0; i < rank; i++) {
        for (const next of tripleExclusions[chosen[i] * cellCount + x]) blocked[next]++;
      }
      chosen[rank] = x;
      visit(x, rank + 1, firstDue, requiredIndex + Number(x === required[requiredIndex]));
      for (const row of membership[x]) {
        if (!--hits[row]) { due[last[row]]++; missing++; }
      }
      for (const next of pairExclusions[x]) blocked[next]--;
      for (let i = 0; i < rank; i++) {
        for (const next of tripleExclusions[chosen[i] * cellCount + x]) blocked[next]--;
      }
    }
  }
  visit(-1, 0, 0, 0);
  return {count: targetRed, maxNodes: nodeLimit, nodes, models: profiles.length,
          stopped, keep: profiles, window69: Boolean(options.window69)};
};
