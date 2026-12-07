/** Enumerate partitions into the fewest certified rectangles. The caller receives
 * real rectangle indices, so a successful placement can recover each tile. */
export function minimumPanelPartitions(target, rectangles, visit, excess = 0, limit = 1000) {
  const containing = new Map();
  const seenShapes = new Set();
  for (const [index, [u, v, hex]] of rectangles.entries()) {
    const mask = BigInt("0x" + hex);
    const key = [u, v, hex].join(",");
    if (!mask || (mask & ~target) || seenShapes.has(key)) continue;
    seenShapes.add(key);
    const rectangle = {index, mask};
    for (let labels = mask; labels; labels &= labels - 1n) {
      const bit = labels & -labels;
      if (!containing.has(bit)) containing.set(bit, []);
      containing.get(bit).push(rectangle);
    }
  }

  const choices = new Map();
  const minimum = new Map([[0n, 0]]);
  function options(mask) {
    if (choices.has(mask)) return choices.get(mask);
    let best;
    for (let labels = mask; labels; labels &= labels - 1n) {
      const bit = labels & -labels;
      const options = (containing.get(bit) || []).filter(p => !(p.mask & ~mask));
      if (best === undefined || options.length < best.length) best = options;
      if (!best.length) break;
    }
    choices.set(mask, best);
    return best;
  }

  function cost(mask) {
    if (minimum.has(mask)) return minimum.get(mask);
    let best = Infinity;
    for (const piece of options(mask)) best = Math.min(best, 1 + cost(mask ^ piece.mask));
    minimum.set(mask, best);
    return best;
  }

  let witnesses = 0, limited = false, answer;
  const path = [];
  function enumerate(mask, capacity) {
    if (limited || answer || cost(mask) > capacity) return;
    if (mask === 0n) {
      if (witnesses === limit) { limited = true; return; }
      witnesses++;
      answer = visit(path);
      return;
    }
    for (const {index, mask: piece} of options(mask)) {
      path.push(index);
      enumerate(mask ^ piece, capacity - 1);
      path.pop();
      if (limited || answer) return;
    }
  }
  const best = cost(target);
  if (Number.isFinite(best)) enumerate(target, best + excess);
  return {minimum: best, partitions: witnesses, limited, states: minimum.size, answer};
}
