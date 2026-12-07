export function compactCollapse(model, choices, side) {
  const edges = model.edges.slice();
  const gaps = new Map(model.gaps.map(gap => [gap.index, gap]));
  for (const [index, axis] of choices) {
    const [low, high] = gaps.get(index).ends[axis];
    edges.push([high, low, 0]);
  }
  const bits = Array.from({ length: model.count }, (_, node) => 1n << BigInt(node));
  const reach = bits.slice();
  for (const [from, to] of edges) reach[from] |= bits[to];
  for (let via = 0; via < model.count; via++) {
    for (let from = 0; from < model.count; from++) {
      if (reach[from] & bits[via]) reach[from] |= reach[via];
    }
  }
  const groups = new Map();
  const components = reach.map(row => {
    const key = row.toString(16);
    if (!groups.has(key)) groups.set(key, groups.size);
    return groups.get(key);
  });
  const zero = components[model.lower];
  const top = components[model.upper];
  if (zero === top || edges.some(([from, to, strict]) => strict && components[from] === components[to])) {
    return { status: "positive_order_cycle" };
  }
  const count = groups.size;
  const representatives = Array(count).fill(-1);
  components.forEach((component, node) => { representatives[component] = node; });
  const variable = Array(count).fill(-1);
  let variables = 0;
  for (let group = 0; group < count; group++) {
    if (group !== zero && group !== top) variable[group] = variables++;
  }
  const covers = [];
  const strictEdges = [...new Set(edges.filter(([, , value]) => value).map(([a, b]) => components[a] + ',' + components[b]))].map(key => key.split(',').map(Number));
  function precedes(first, second) {
    return Boolean(reach[representatives[first]] & bits[representatives[second]]);
  }
  for (let first = 0; first < count; first++) {
    for (let second = 0; second < count; second++) {
      if (first === second || !precedes(first, second)) continue;
      let intermediate = false;
      for (let middle = 0; middle < count; middle++) {
        if (middle !== first && middle !== second && precedes(first, middle) && precedes(middle, second)) {
          intermediate = true;
          break;
        }
      }
      if (!intermediate) covers.push([first, second]);
    }
  }
  const rectangles = model.rectangles.map(ends => ends.map(node => components[node]));
  const uncollapsed = model.gaps.filter(gap => gap.ends.every(([from, to]) => components[from] !== components[to]))
    .map(gap => gap.index);
  return { status: "order", variables, variable, components, zero, top, side, covers, strictEdges, rectangles, uncollapsed };
}

export function solveCollapsedInventory(compact, positive, inventory, linear, integerFarkas, options = {}) {
  if (compact.status !== "order") return { status: compact.status };
  const { variables, variable, zero, top, side } = compact;
  const labels = inventory.slice().sort((a, b) => a - b);
  if (labels.length !== positive.length || new Set(labels).size !== labels.length ||
      labels.reduce((sum, label) => sum + label * (label + 1), 0) !== side ** 2) {
    throw new Error("invalid target inventory");
  }
  const rows = [], bounds = [], upperRows = [];
  function add(row, bound) { rows.push(row); bounds.push(bound); }
  for (let column = 0; column < variables; column++) {
    const row = Array(variables).fill(0);
    row[column] = 1;
    upperRows.push(rows.length);
    add(row, side);
  }
  function expression(terms) {
    const row = Array(variables).fill(0);
    let constant = 0;
    for (const [group, coefficient] of terms) {
      if (group === top) constant += coefficient * side;
      else if (group !== zero) row[variable[group]] += coefficient;
    }
    return { row, constant };
  }
  for (const [before, after] of compact.covers) {
    if (before === zero || after === top) continue;
    const form = expression([[before, 1], [after, -1]]);
    add(form.row, -form.constant);
  }
  if (options.integerSteps) {
    for (const [before, after] of compact.strictEdges) {
      const form = expression([[before, 1], [after, -1]]);
      add(form.row, -form.constant - 1);
    }
  }
  const sums = [];
  for (const index of positive) {
    const [x, right, y, high] = compact.rectangles[index];
    const difference = expression([[right, 1], [x, -1], [high, -1], [y, 1]]);
    add(difference.row, 1 - difference.constant);
    add(difference.row.map(value => -value), 1 + difference.constant);
    const sum = expression([[right, 1], [x, -1], [high, 1], [y, -1]]);
    sums.push(sum);
    add(sum.row, 2 * labels.at(-1) + 1 - sum.constant);
    add(sum.row.map(value => -value), sum.constant - (2 * labels[0] + 1));
  }
  function linearLabels(coefficients, constant, scale = 2) {
    const row = Array(variables).fill(0);
    let offset = scale * constant;
    for (let slot = 0; slot < positive.length; slot++) {
      const a = coefficients[slot];
      if (!a) continue;
      offset += a * (sums[slot].constant - 1);
      for (let column = 0; column < variables; column++) row[column] += a * sums[slot].row[column];
    }
    return { row, bound: -offset };
  }
  const total = labels.reduce((sum, label) => sum + label, 0);
  const all = labels.map(() => 1);
  const sum = linearLabels(all, -total);
  add(sum.row, sum.bound);
  add(sum.row.map(value => -value), -sum.bound);
  for (const cut of options.cuts || []) {
    const constraint = linearLabels(cut.coefficients, cut.constant);
    add(constraint.row, constraint.bound);
  }
  for (const [slot, label] of options.fixed || []) {
    const form = sums[slot];
    add(form.row, 2 * label + 1 - form.constant);
    add(form.row.map(value => -value), form.constant - 2 * label - 1);
  }
  const majorizations = new Set();
  function addSubset(subset) {
    const key = subset.slice().sort((a, b) => a - b).join(",");
    if (majorizations.has(key)) return false;
    majorizations.add(key);
    const coefficients = labels.map(() => 0);
    for (const slot of subset) coefficients[slot] = -1;
    const floor = labels.slice(0, subset.length).reduce((sum, label) => sum + label, 0);
    const cut = linearLabels(coefficients, floor);
    add(cut.row, cut.bound);
    return true;
  }
  for (const key of options.previousSubsets || []) addSubset(key.split(",").map(Number));
  const history = [];
  const flowCuts = new Map();
  const evaluate = (form, point) => form.constant + form.row.reduce((sum, a, i) => sum + a * point[i], 0);
  for (let round = 0; round < (options.rounds ?? 32); round++) {
    const result = linear.feasible(rows, bounds, variables, options.pivotLimit ?? 20000);
    history.push({ round, status: result.status, pivots: result.pivots, rows: rows.length });
    if (result.status !== "feasible") {
      const certificate = result.status === "infeasible" && result.dual ?
        integerFarkas(rows, bounds, result.dual, upperRows) : null;
      return { status: certificate ? "certified_infeasible" : "numerical_" + result.status,
        variables, history, certificate, flowCuts:[...flowCuts.values()], majorizations: [...majorizations], rowCount: rows.length,
        replay: certificate && options.replay ? options.replay(rows, bounds, certificate) : null };
    }
    const assigned = sums.map(form => (evaluate(form, result.point) - 1) / 2);
    const sorted = assigned.map((value, slot) => [value, slot]).sort((a, b) => a[0] - b[0] || a[1] - b[1]);
    let actual = 0, needed = 0, added = 0;
    for (let size = 1; size < assigned.length; size++) {
      actual += sorted[size - 1][0];
      needed += labels[size - 1];
      if (actual < needed - 1e-6) {
        if (!addSubset(sorted.slice(0, size).map(row => row[1]))) {
          return { status: "repeated_majorization", variables, history };
        }
        added++;
      }
    }
    if (options.flow) {
      for (const cut of options.flow.separate(result.point)) {
        if(flowCuts.has(cut.key))return {status:"repeated_flow_cut", variables, history};
        flowCuts.set(cut.key, {axis:cut.axis, subset:cut.subset, neighbors:cut.neighbors});
        add(cut.row, cut.bound);
        added++;
      }
    }
    if (added) continue;
    const value = group => group === zero ? 0 : group === top ? side : result.point[variable[group]];
    const poses = positive.map((index, slot) => {
      const [x, right, y, high] = compact.rectangles[index].map(value);
      return [assigned[slot], x, y, right - x, high - y];
    });
    const area = poses.reduce((sum, pose) => sum + pose[3] * pose[4], 0);
    const deficit = labels.reduce((sum, label) => sum + label * label, 0) -
      assigned.reduce((sum, label) => sum + label * label, 0);
    const nearest = Array(labels.length);
    sorted.forEach((row, i) => { nearest[row[1]] = labels[i]; });
    const output = { status: "feasible_relaxation", variables, history, assigned, flowCuts:[...flowCuts.values()],
      point: result.point, deficit, area, nearest, majorizations: [...majorizations], rowCount: rows.length };
    if (assigned.every((value, slot) => Math.abs(value - nearest[slot]) < 1e-6)) {
      const floor = group => Math.floor(value(group) + 1e-6);
      const tiles = positive.map((index, slot) => {
        const [x, right, y, high] = compact.rectangles[index].map(floor);
        return [nearest[slot], x, y, right - x, high - y];
      });
      const valid = tiles.every(([label, x, y, w, h], i) =>
        [x, y, w, h].every(Number.isInteger) && x >= 0 && y >= 0 && x + w <= side && y + h <= side &&
        Math.min(w, h) === label && Math.max(w, h) === label + 1 &&
        tiles.slice(0, i).every(([, u, v, a, b]) => x + w <= u || u + a <= x || y + h <= v || v + b <= y));
      return { ...output, status: valid ? "packing" : "integer_recovery_diagnostic", tiles };
    }
    return output;
  }
  return { status: "round_limit", variables, history, flowCuts:[...flowCuts.values()], majorizations: [...majorizations], rowCount: rows.length };
}
