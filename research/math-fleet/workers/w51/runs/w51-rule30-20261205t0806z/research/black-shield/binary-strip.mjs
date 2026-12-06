/** An ordered decision diagram for finite rows, scanned from west to east. */
export function symbolicStrip(width) {
  if (!Number.isInteger(width) || width < 1 || width > 30) {
    throw new RangeError('The explicit numerical row encoding supports widths 1 through 30');
  }
  const left = [0, 1];
  const right = [0, 1];
  const cardinality = [0n, 1n];
  const unique = new Map();
  const images = [new Map(), new Map()];
  let frontierStates = 0;

  function node(zero, one) {
    if (zero === 0 && one === 0) return 0;
    const key = zero + ',' + one;
    let id = unique.get(key);
    if (id !== undefined) return id;
    id = left.length;
    if (id >= 2 ** 29) throw new RangeError('The two-bit configuration tag would overflow');
    unique.set(key, id);
    left.push(zero);
    right.push(one);
    cardinality.push(cardinality[zero] + cardinality[one]);
    return id;
  }

  let all = 1;
  for (let i = 0; i < width; i++) all = node(all, all);

  function step(input, center) {
    const cached = images[center].get(input);
    if (cached !== undefined) return cached;
    const memo = new Map();

    // A configuration packs the old input-diagram node after the current
    // bit, the current input bit, and the preceding input bit. Scanning one
    // more input bit produces exactly one output bit of Rule 30.
    function advance(frontier, depth) {
      const states = Array.from(frontier).sort((a, b) => a - b);
      if (states.length === 0) return 0;
      const key = depth + ':' + states.join(',');
      const old = memo.get(key);
      if (old !== undefined) return old;
      frontierStates++;
      const succeeding = [new Set(), new Set()];
      for (const state of states) {
        const previous = state & 1;
        const current = (state >>> 1) & 1;
        const source = state >>> 2;
        for (let inputBit = 0; inputBit <= 1; inputBit++) {
          // At the right edge the input language has already accepted; this
          // final choice is the unrestricted exterior, not another row bit.
          const child = depth === width - 1 ? 1 : inputBit ? right[source] : left[source];
          if (child === 0) continue;
          const outputBit = previous ^ (current | inputBit);
          succeeding[outputBit].add((child << 2) | (inputBit << 1) | current);
        }
      }
      const children = depth === width - 1
        ? succeeding.map(set => Number(set.size > 0))
        : succeeding.map(set => advance(set, depth + 1));
      const result = node(children[0], children[1]);
      memo.set(key, result);
      return result;
    }

    const start = [];
    if (left[input]) start.push((left[input] << 2) | center);
    if (right[input]) start.push((right[input] << 2) | 2 | center);
    const result = advance(start, 0);
    images[center].set(input, result);
    return result;
  }

  function values(root, limit = 1000000) {
    if (cardinality[root] > BigInt(limit)) throw new RangeError('Too many rows to expand');
    const output = [];
    function visit(id, depth, row) {
      if (id === 0) return;
      if (id === 1) {
        output.push(row);
        return;
      }
      visit(left[id], depth + 1, row);
      visit(right[id], depth + 1, row + 2 ** depth);
    }
    visit(root, 0, 0);
    return output;
  }

  function fromRows(input) {
    function build(rows, depth) {
      if (rows.length === 0) return 0;
      if (depth === width) return 1;
      const groups = [[], []];
      for (const row of rows) groups[Math.floor(row / 2 ** depth) % 2].push(row);
      return node(build(groups[0], depth + 1), build(groups[1], depth + 1));
    }
    return build(Array.from(new Set(input)), 0);
  }

  return {
    all, step, values, fromRows,
    child: (id, bit) => bit ? right[id] : left[id],
    count: id => cardinality[id],
    first: id => left[id] === 0 ? 1 : right[id] === 0 ? 0 : -1,
    nodes: () => left.length,
    frontiers: () => frontierStates
  };
}
