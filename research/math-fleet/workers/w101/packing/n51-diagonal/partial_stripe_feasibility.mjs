// Exact row/column checkerboard-stripe feasibility for a partially oriented
// placement before horizontal coordinates have been recovered. Charges are
// measured in half-cells since every nonzero stripe contribution is even.
export function makeStripeFeasibility(labels, useActiveCut = false, maximumCycleRank = null) {
  if (maximumCycleRank !== null && (!Number.isInteger(maximumCycleRank) || maximumCycleRank < 0 || maximumCycleRank > 16))
    throw Error("Unsupported cycle rank bound");
  const amounts = labels.map(k => BigInt((k + k % 2) / 2));
  const offset = amounts.reduce((a,b) => a+b, 0n);
  const empty = 1n << offset;
  const cache = new Map([[0, empty]]);
  function signedCharges(mask) {
    const cached = cache.get(mask);
    if (cached !== undefined) return cached;
    const least = mask & -mask;
    const w = amounts[31 - Math.clz32(least)];
    const bits = signedCharges(mask ^ least);
    const result = (bits << w) | (bits >> w);
    if (cache.size > 150000) {cache.clear(); cache.set(0,empty);}
    cache.set(mask,result);
    return result;
  }
  // c is the unknown signed charge of the already X-oriented tiles, d is
  // the known Y charge. A future tile has independent signs in X+Y and X-Y:
  // equal signs select the X orientation, opposite signs the Y orientation.
  // Thus both -c-d and -c+d must be attainable signed sums on the same pool.
  return function feasible(remaining, fixedX, fixedY, line, trace) {
    const r = signedCharges(remaining);
    const d = BigInt(Math.abs(fixedY));
    const allowed = signedCharges(fixedX) & (r << d) & (r >> d);
    if (!allowed || !useActiveCut || trace === undefined) return Boolean(allowed);

    // Each already covered horizontal row has equally many even and odd
    // columns. For its odd-width intervals, the left-endpoint signs sum to
    // zero; consequently exactly half the active odd-width rectangles have
    // positive sign. All horizontal charge below this line already cancels.
    // The fixed rectangles' remaining charge is the signed sum of their
    // protruding heights above the line. Test that possible set as well.
    const heights = [];
    let total = 0;
    for (const [, start, width, height] of trace) {
      const remainder = start + height - line;
      if (width % 2 && start <= line && remainder > 0) {
        heights.push(remainder); total += remainder;
      }
    }
    if (heights.length % 2 || total % 2) return false;
    const positive = heights.length / 2, sums = Array(positive + 1).fill(0n);
    sums[0] = 1n;
    let processed = 0;
    for (const height of heights) {
      processed++;
      for (let k = Math.min(positive, processed); k > 0; k--)
        sums[k] |= sums[k - 1] << BigInt(height);
    }
    const origin = offset - BigInt(total / 2);
    if (origin < 0n) throw Error("Active heights exceed the complete stripe weights");
    const surviving = allowed & (sums[positive] << origin);
    if (!surviving || maximumCycleRank === null) return Boolean(surviving);
    const history = historyStripeCharges(trace, line, offset, maximumCycleRank);
    return history === null || Boolean(surviving & history);
  };
}

// A trace describes an exact cover along one axis up to and including 'line'.
// Give each seen odd-width tile a sign according to its left endpoint parity.
// Every covered row has zero signed sum. Subtracting neighboring row equations
// gives flow balance at every start/end level, with all future ends merged.
// Every feasible layout therefore has a balanced unit flow on this multigraph.
// Its fixed stripe charge is the sum of sign * fullHeight / 2 over the edges.
export function historyStripeCharges(trace, line, offset, maximumCycleRank) {
  const vertices = new Map();
  const unionParent = [], adjacent = [], chords = [];
  function vertex(level) {
    if (vertices.has(level)) return vertices.get(level);
    const i = vertices.size;
    vertices.set(level, i);
    unionParent.push(i);
    adjacent.push([]);
    return i;
  }
  function root(i) {
    while (i !== unionParent[i]) {
      unionParent[i] = unionParent[unionParent[i]];
      i = unionParent[i];
    }
    return i;
  }
  for (const [, start, width, height] of trace) {
    if (width % 2 === 0) continue;
    if (start > line || height % 2) throw Error("Invalid oblong event trace");
    const from = vertex(start), to = vertex(Math.min(start + height, line + 1));
    const a = root(from), b = root(to);
    const edge = {from, to, weight: height / 2};
    if (a === b) {
      chords.push(edge);
      if (chords.length > maximumCycleRank) return null;
    } else {
      unionParent[a] = b;
      adjacent[from].push([to, edge]);
      adjacent[to].push([from, edge]);
    }
  }
  // For fixed chord signs the balance equations determine every tree-edge
  // sign, by eliminating one leaf at a time. Disconnected components are fine.
  const visited = new Set(), parents = [], order = [];
  for (let r = 0; r < vertices.size; r++) {
    if (visited.has(r)) continue;
    visited.add(r);
    const stack = [r];
    while (stack.length) {
      const i = stack.pop();
      order.push(i);
      for (const [j, edge] of adjacent[i]) {
        if (visited.has(j)) continue;
        visited.add(j);
        parents[j] = [i, edge];
        stack.push(j);
      }
    }
  }
  const balances = new Int16Array(vertices.size);
  let bits = 0n;
  // Simultaneous reversal negates the charge. Fix one chord sign and include
  // both charges explicitly to halve the number of assignments.
  const assignments = 2 ** Math.max(0, chords.length - 1);
  for (let assignment = 0; assignment < assignments; assignment++) {
    balances.fill(0);
    let charge = 0, feasible = true;
    for (let k = 0; k < chords.length; k++) {
      const edge = chords[k];
      const sign = k === 0 || (assignment & (2 ** (k - 1))) !== 0 ? 1 : -1;
      balances[edge.from] += sign;
      balances[edge.to] -= sign;
      charge += sign * edge.weight;
    }
    for (let k = order.length - 1; k >= 0; k--) {
      const i = order[k];
      if (parents[i] === undefined) {
        if (balances[i] !== 0) { feasible = false; break; }
        continue;
      }
      const [parent, edge] = parents[i];
      if (Math.abs(balances[i]) !== 1) { feasible = false; break; }
      const sign = i === edge.from ? -balances[i] : balances[i];
      charge += sign * edge.weight;
      balances[parent] += balances[i];
    }
    if (feasible) bits |= (1n << (offset + BigInt(charge))) | (1n << (offset - BigInt(charge)));
  }
  return bits;
}
