export const criticalSearchFactory = (lp, replay) => {
  function prepare(poses) {
    let state = 1;
    const random = () => ((state = (Math.imul(state, 1664525) + 1013904223) >>> 0) / 4294967296);
    const original = lp.orderings(poses, 0, 0, random);
    const xRank = Array(poses.length), yRank = Array(poses.length);
    original.xOrder.forEach((value, index) => xRank[value] = index);
    original.yOrder.forEach((value, index) => yRank[value] = index);
    const pairs = [], indexByPair = {};
    for (const axis of ["x", "y"]) {
      original[axis + "Edges"].forEach((ends, before) => {
        for (const after of ends) {
          const key = [before, after].sort((a, b) => a - b).join(",");
          indexByPair[key] = pairs.length;
          const xBefore = xRank[before] < xRank[after] ? before : after;
          const yBefore = yRank[before] < yRank[after] ? before : after;
          pairs.push({ axis, xBefore, xAfter: xBefore === before ? after : before,
            yBefore, yAfter: yBefore === before ? after : before });
        }
      });
    }
    return { pairs, indexByPair, xOrder: original.xOrder, yOrder: original.yOrder };
  }

  function graphFor(prepared, count, flips) {
    const changed = new Set(flips);
    const graph = { xOrder: prepared.xOrder, yOrder: prepared.yOrder,
      xEdges: Array.from({ length: count }, () => []),
      yEdges: Array.from({ length: count }, () => []) };
    prepared.pairs.forEach((pair, index) => {
      const axis = changed.has(index) ? (pair.axis === "x" ? "y" : "x") : pair.axis;
      graph[axis + "Edges"][pair[axis + "Before"]].push(pair[axis + "After"]);
    });
    return graph;
  }

  function inspect(poses, prepared, flips) {
    const graph = graphFor(prepared, poses.length, flips);
    const labels = poses.map(row => row[0]);
    const x = lp.longest(graph.xEdges, graph.xOrder, labels);
    const y = lp.longest(graph.yEdges, graph.yOrder, labels);
    let result;
    if (x.extent <= 198 && y.extent <= 198) {
      result = lp.solve(198, poses, { graph });
      if (result.status === "packing") {
        return { packing: result, replay: replay(result.tiles, 198), flips };
      }
    }
    const paths = [];
    if (x.extent > 198) paths.push(x.path);
    if (y.extent > 198) paths.push(y.path);
    if (result) {
      const indexByLabel = new Map(labels.map((label, index) => [label, index]));
      for (const cut of result.cuts) paths.push(cut.path.map(label => indexByLabel.get(label)));
    }
    const changed = new Set(flips), choices = new Set();
    for (const path of paths) {
      for (let index = 1; index < path.length; index++) {
        const key = [path[index - 1], path[index]].sort((a, b) => a - b).join(",");
        const pair = prepared.indexByPair[key];
        if (pair === undefined) throw Error("Critical edge missing");
        if (!changed.has(pair)) choices.add(pair);
      }
    }
    const half = labels.map(label => label + 0.5);
    const halfX = lp.longest(graph.xEdges, graph.xOrder, half).extent;
    const halfY = lp.longest(graph.yEdges, graph.yOrder, half).extent;
    const excess = Math.max(0, x.extent - 198) + Math.max(0, y.extent - 198);
    const score = excess + 0.01 * (Math.max(0, halfX - 198) + Math.max(0, halfY - 198));
    return { flips, choices: [...choices], score, minExtents: [x.extent, y.extent],
      lpStatus: result?.status, cuts: result?.cuts, pivots: result?.pivots };
  }

  function step(poses, previous, beamWidth) {
    const prepared = prepare(poses);
    const queue = previous?.beam ?? [inspect(poses, prepared, [])];
    const depth = (previous?.depth ?? 0) + 1;
    const seen = new Set(), candidates = [], outcomes = {};
    for (const current of queue) {
      for (const pair of current.choices) {
        const flips = [...current.flips, pair].sort((a, b) => a - b);
        const key = flips.join(",");
        if (seen.has(key)) continue;
        seen.add(key);
        const result = inspect(poses, prepared, flips);
        if (result.packing) return { depth, found: result, visited: seen.size, prior: previous?.history ?? [] };
        const status = result.lpStatus ?? "integer_minimum_path_obstruction";
        outcomes[status] = (outcomes[status] ?? 0) + 1;
        candidates.push(result);
      }
    }
    candidates.sort((a, b) => a.score - b.score || a.choices.length - b.choices.length ||
      a.flips.join(",").localeCompare(b.flips.join(",")));
    const history = [...(previous?.history ?? []), {
      depth, visited: seen.size, outcomes, best: candidates[0]?.score,
      retained: Math.min(beamWidth, candidates.length), pruned: Math.max(0, candidates.length - beamWidth)
    }];
    return { depth, history, beam: candidates.slice(0, beamWidth), exhausted: candidates.length === 0 };
  }
  return { prepare, graphFor, inspect, step };
};
