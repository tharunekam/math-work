export function searchCollapsedInventory(model, side, positive, inventory, engines, options = {}, previous = null) {
  const { solveContactOrder, compactCollapse, solveCollapsedInventory, linear, integerFarkas, replay } = engines;
  const pending = previous ? previous.pending.slice() : [[]];
  const records = previous ? previous.records.slice() : [];
  const byIndex = new Map(model.gaps.map(gap => [gap.index, gap]));
  const started = Date.now();
  const previousCount = records.length;
  while (pending.length && records.length - previousCount < (options.nodes ?? 100) &&
      Date.now() - started < (options.milliseconds ?? 25000)) {
    const trail = pending.pop();
    const edges = model.edges.slice();
    for (const [gapIndex, axis] of trail) {
      const [low, high] = byIndex.get(gapIndex).ends[axis];
      edges.push([high, low, 0]);
    }
    const order = solveContactOrder({ ...model, edges }, options.orderNodes ?? 2000);
    if (order.status === "strict_order_contradiction" || order.status === "no_collapsed_order") {
      records.push({ trail, status: order.status, order });
      continue;
    }
    const choices = [...trail, ...(order.initialForces || [])];
    const compact = compactCollapse(model, choices, side);
    if (compact.status !== "order") {
      records.push({ trail, choices, status: compact.status });
      continue;
    }
    const result = solveCollapsedInventory(compact, positive, inventory, linear, integerFarkas, {
      rounds: options.rounds ?? 48, pivotLimit: options.pivotLimit ?? 20000, replay
    });
    if (result.status === "certified_infeasible") {
      records.push({ trail, forced: order.initialForces, status: result.status, result });
      continue;
    }
    if (result.status === "packing") {
      records.push({ trail, forced: order.initialForces, status: "packing", result });
      return { status: "packing", records, pending, tiles: result.tiles };
    }
    if (result.status !== "feasible_relaxation") {
      records.push({ trail, forced: order.initialForces, status: "unresolved_lp", result });
      continue;
    }
    const value = group => group === compact.zero ? 0 : group === compact.top ? side :
      result.point[compact.variable[group]];
    let largest = -1;
    let maximum = -1;
    for (const index of compact.uncollapsed) {
      const [x, right, y, high] = compact.rectangles[index].map(value);
      const area = (right - x) * (high - y);
      if (area > maximum) { maximum = area; largest = index; }
    }
    if (largest < 0) {
      records.push({ trail, forced: order.initialForces, status: "fractional_complete_floorplan", result });
    } else {
      records.push({ trail, forced: order.initialForces, status: "split_gap", gap: largest,
        relaxationArea: result.area, squareDeficit: result.deficit, gapArea: maximum,
        relaxationRounds: result.history.length });
      pending.push([...trail, [largest, 1]], [...trail, [largest, 0]]);
    }
  }
  const unresolved = records.some(row =>
    row.status === "unresolved_lp" || row.status === "fractional_complete_floorplan");
  return {
    status: pending.length ? "search_limit" : unresolved ? "relaxation_survivors" : "certified_exhausted",
    records, pending, elapsedMs: (previous?.elapsedMs || 0) + Date.now() - started
  };
}
