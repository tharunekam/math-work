// For an even-width board, each covered row has zero total column-stripe
// charge. Only odd-width intervals contribute, with sign determined by the
// unknown horizontal coordinate. Subtract two consecutive row equations:
// at every past endpoint, incoming and outgoing signs balance. Sum this
// identity over a connected component of the completed intervals. Exactly
// half its surviving intervals must have positive sign.
export function frontierGroups(line, trace) {
  const parents = new Map();
  function root(vertex) {
    let representative = vertex;
    while (parents.has(representative)) representative = parents.get(representative);
    while (parents.has(vertex)) {
      const next = parents.get(vertex);
      parents.set(vertex, representative);
      vertex = next;
    }
    return representative;
  }
  const active = [];
  for (const [, start, width, height] of trace) {
    if (width % 2 === 0 || start > line) continue;
    const end = start + height;
    if (end > line) {
      active.push([start, end]);
    } else {
      const left = root(start), right = root(end);
      if (left !== right) parents.set(left, right);
    }
  }
  const groups = new Map();
  for (const [start, end] of active) {
    const vertex = root(start);
    if (!groups.has(vertex)) groups.set(vertex, []);
    groups.get(vertex).push(end);
  }
  return [...groups.values()].map(ends => ends.sort((a,b) => a-b));
}

// Take exactly half the protruding heights in each component. Fixed tiles
// below the cut have zero total column charge. In half-cell units their full
// charge is thus the chosen sum minus half the total protruding height.
export function componentCharges(groups, line, offset, allowed) {
  let possible = 1n, total = 0;
  for (const ends of groups) {
    if (ends.length % 2) return false;
    const count = ends.length / 2;
    const sums = Array(count + 1).fill(0n);
    sums[0] = possible;
    let processed = 0;
    for (const end of ends) {
      const height = end - line;
      total += height;
      processed++;
      for (let k = Math.min(processed, count); k > 0; k--)
        sums[k] |= sums[k-1] << BigInt(height);
    }
    possible = sums[count];
  }
  if (total % 2) return false;
  const origin = offset - BigInt(total / 2);
  if (origin < 0n) throw Error("Frontier heights exceed the full stripe weights");
  return Boolean(allowed & (possible << origin));
}

// Future events can merge two old components precisely when live intervals
// in both meet the same future endpoint. Recording grouped absolute ends
// preserves all later component tests in a negative-cache entry.
export function frontierKey(groups) {
  return groups.map(ends => ends.join(",")).sort().join(";");
}
