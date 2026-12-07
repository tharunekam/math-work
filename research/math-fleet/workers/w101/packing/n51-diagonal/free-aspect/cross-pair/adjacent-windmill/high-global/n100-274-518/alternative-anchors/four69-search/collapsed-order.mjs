export function contactOrder(data, target, useSeparations = true) {
  const count = data.count + 2;
  const lower = data.count;
  const upper = lower + 1;
  function endpoint(index, axis, end) {
    const position = data.forms[index][axis];
    const dimension = data.forms[index][axis + 2];
    const constant = position.constant + (end ? dimension.constant : 0);
    const nonzero = position.coefficients.flatMap((value, column) => {
      const coefficient = value + (end ? dimension.coefficients[column] : 0);
      return coefficient ? [[column, coefficient]] : [];
    });
    if (!nonzero.length && constant === 0) return lower;
    if (!nonzero.length && constant === data.side) return upper;
    if (constant === 0 && nonzero.length === 1 && nonzero[0][1] === 1) return nonzero[0][0];
    throw new Error("non-segment endpoint");
  }
  const edges = [[lower, upper, 1]];
  for (let node = 0; node < data.count; node++) edges.push([lower, node, 0], [node, upper, 0]);
  const rectangles = data.rectangles.map((_, index) =>
    [endpoint(index, 0, false), endpoint(index, 0, true),
     endpoint(index, 1, false), endpoint(index, 1, true)]);
  const gaps = [];
  for (let index = 0; index < rectangles.length; index++) {
    const [left, right, bottom, top] = rectangles[index];
    const positive = index < data.tiles.length || index === data.tiles.length + target;
    edges.push([left, right, Number(positive)], [bottom, top, Number(positive)]);
    if (!positive) gaps.push({ index, ends: [[left, right], [bottom, top]] });
  }
  if (useSeparations) {
    for (const separation of data.separations) {
      const offset = separation.axis * 2;
      edges.push([rectangles[separation.before][offset + 1],
        rectangles[separation.after][offset], 0]);
    }
  }
  return { count, lower, upper, edges, gaps, rectangles };
}

export function solveContactOrder(model, limit = 10000) {
  const n = model.count;
  const bits = Array.from({ length: n }, (_, node) => 1n << BigInt(node));
  const reach = bits.slice();
  const strict = Array(n).fill(0n);
  for (const [from, to, positive] of model.edges) {
    reach[from] |= bits[to];
    if (positive) strict[from] |= bits[to];
  }
  for (let middle = 0; middle < n; middle++) {
    for (let from = 0; from < n; from++) {
      if (!(reach[from] & bits[middle])) continue;
      if (strict[from] & bits[middle]) strict[from] |= reach[middle];
      strict[from] |= strict[middle];
      reach[from] |= reach[middle];
    }
  }
  if (strict.some((row, node) => row & bits[node])) {
    return { status: "strict_order_contradiction", nodes: 1 };
  }
  function collapse(state, [low, high]) {
    if (state.strict[low] & bits[high]) throw new Error("positive interval collapse");
    const reachable = state.reach[low];
    const positive = state.strict[low];
    for (let from = 0; from < n; from++) {
      if (!(state.reach[from] & bits[high])) continue;
      if (state.strict[from] & bits[high]) state.strict[from] |= reachable;
      state.strict[from] |= positive;
      state.reach[from] |= reachable;
    }
  }
  const stack = [{ reach, strict, choices: [] }];
  const initialForces = [];
  let nodes = 0;
  let conflicts = 0;
  let forced = 0;
  let rootConflict = null;
  while (stack.length && nodes < limit) {
    const state = stack.pop();
    nodes++;
    while (true) {
      let required = null;
      let branch = null;
      let conflict = false;
      for (const gap of model.gaps) {
        const [[x, right], [y, top]] = gap.ends;
        if ((state.reach[right] & bits[x]) || (state.reach[top] & bits[y])) continue;
        const positiveX = Boolean(state.strict[x] & bits[right]);
        const positiveY = Boolean(state.strict[y] & bits[top]);
        if (positiveX && positiveY) {
          conflict = true;
          if (nodes === 1) rootConflict = gap.index;
          break;
        }
        if (positiveX || positiveY) {
          required = { gap, axis: positiveX ? 1 : 0 };
          break;
        }
        if (!branch) branch = gap;
      }
      if (conflict) { conflicts++; break; }
      if (required) {
        const { gap, axis } = required;
        collapse(state, gap.ends[axis]);
        state.choices.push([gap.index, axis]);
        if (nodes === 1) initialForces.push([gap.index, axis]);
        forced++;
        continue;
      }
      if (!branch) {
        const heights = Array(n).fill(0);
        for (let node = 0; node < n; node++) {
          for (let from = 0; from < n; from++) if (state.strict[from] & bits[node]) heights[node]++;
        }
        for (const [from, to, positive] of model.edges) {
          if (heights[from] + positive > heights[to]) throw new Error("invalid order witness");
        }
        for (const gap of model.gaps) {
          if (gap.ends.every(([low, high]) => heights[low] !== heights[high])) {
            throw new Error("noncollapsed gap in order witness");
          }
        }
        return { status: "feasible_collapsed_order", nodes, conflicts, forced,
          initialForces, heights, choices: state.choices };
      }
      const other = { reach: state.reach.slice(), strict: state.strict.slice(),
        choices: [...state.choices, [branch.index, 1]] };
      collapse(other, branch.ends[1]);
      stack.push(other);
      state.choices.push([branch.index, 0]);
      collapse(state, branch.ends[0]);
      stack.push(state);
      break;
    }
  }
  return { status: stack.length ? "order_search_limit" : "no_collapsed_order",
    nodes, conflicts, forced, initialForces, rootConflict };
}
