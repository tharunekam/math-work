import { fixedOrderLp } from "./fixed-order-lp.mjs";

export const makeOrderingSearch = (solver) => {
  function copyGraph(graph) {
    return { xEdges: graph.xEdges.map(row => row.slice()),
      yEdges: graph.yEdges.map(row => row.slice()),
      xOrder: graph.xOrder.slice(), yOrder: graph.yOrder.slice() };
  }

  function search(side, poses, options = {}) {
    let randomState = (options.seed ?? 1) >>> 0;
    const random = () => {
      randomState = (Math.imul(randomState, 1664525) + 1013904223) >>> 0;
      return randomState / 4294967296;
    };
    const labels = poses.map(tile => tile[0]);
    const count = labels.length;
    const half = labels.map(label => label + 0.5);
    const initial = solver.solve(side, poses, { seed: options.seed ?? 1,
      noise: options.noise ?? 0, cutLimit: 256 });
    if (initial.status === "packing") return { iterations: 0, result: initial, lpCalls: 1 };
    let graph = copyGraph(initial.graph);
    let rankX = Array(count);
    let rankY = Array(count);
    function ranks() {
      graph.xOrder.forEach((index, rank) => { rankX[index] = rank; });
      graph.yOrder.forEach((index, rank) => { rankY[index] = rank; });
    }
    ranks();

    function measure() {
      const x = solver.longest(graph.xEdges, graph.xOrder, half);
      const y = solver.longest(graph.yEdges, graph.yOrder, half);
      const excessX = Math.max(0, x.extent - side);
      const excessY = Math.max(0, y.extent - side);
      return { x, y, score: excessX * excessX + excessY * excessY };
    }

    function flip(i, j) {
      const xBefore = rankX[i] < rankX[j] ? i : j;
      const xAfter = xBefore === i ? j : i;
      const yBefore = rankY[i] < rankY[j] ? i : j;
      const yAfter = yBefore === i ? j : i;
      const at = graph.xEdges[xBefore].indexOf(xAfter);
      if (at !== -1) {
        graph.xEdges[xBefore].splice(at, 1);
        graph.yEdges[yBefore].push(yAfter);
      } else {
        const other = graph.yEdges[yBefore].indexOf(yAfter);
        if (other === -1) throw new Error("missing pair ordering");
        graph.yEdges[yBefore].splice(other, 1);
        graph.xEdges[xBefore].push(xAfter);
      }
    }

    function chooseMove(state) {
      if (random() < 0.08) {
        const first = Math.floor(random() * count);
        let second = Math.floor(random() * (count - 1));
        if (second >= first) second++;
        return [first, second];
      }
      const preferX = state.x.extent >= state.y.extent;
      const path = ((random() < 0.8) === preferX ? state.x : state.y).path;
      if (path.length < 2) return [graph.xOrder[0], graph.xOrder[1]];
      const edge = Math.floor(random() * (path.length - 1));
      return [path[edge], path[edge + 1]];
    }

    let current = measure();
    let best = { score: current.score, xExtent: current.x.extent,
      yExtent: current.y.extent, graph: copyGraph(graph) };
    const improvements = [{ iteration: 0, score: best.score, xExtent: best.xExtent, yExtent: best.yExtent }];
    const lpStatuses = { [initial.status]: 1 };
    const examples = [{ iteration: 0, result: initial }];
    let lpCalls = 1;
    let accepted = 0;
    let result = null;
    const seen = new Set();
    let iteration = 0;

    for (; iteration < (options.iterations ?? 20000) && !result; iteration++) {
      const moves = [chooseMove(current)];
      flip(...moves[0]);
      let candidate = measure();
      if (random() < 0.20) {
        moves.push(chooseMove(candidate));
        flip(...moves[1]);
        candidate = measure();
      }
      const phase = (iteration % 4000) / 4000;
      const temperature = 0.05 + 400 * Math.pow(1 - phase, 3);
      const delta = candidate.score - current.score;
      if (delta <= 0 || random() < Math.exp(-delta / temperature)) {
        accepted++;
        current = candidate;
        let improved = false;
        if (current.score < best.score) {
          best = { score: current.score, xExtent: current.x.extent,
            yExtent: current.y.extent, graph: copyGraph(graph) };
          improvements.push({ iteration, score: best.score, xExtent: best.xExtent, yExtent: best.yExtent });
          improved = true;
        }
        if ((improved || iteration % 40 === 0) &&
            current.x.extent <= side + 10 && current.y.extent <= side + 10) {
          const frozen = copyGraph(graph);
          const key = JSON.stringify([frozen.xEdges, frozen.yEdges].map(edges => edges.map(row => row.slice().sort((a, b) => a - b))));
          if (!seen.has(key)) {
            if (seen.size > 4096) seen.clear();
            seen.add(key);
            const checked = solver.solve(side, poses, { graph: frozen, cutLimit: 256 });
            lpCalls++;
            lpStatuses[checked.status] = (lpStatuses[checked.status] || 0) + 1;
            if (examples.length < 12 || checked.status.includes("diagnostic")) {
              examples.push({ iteration, result: checked });
            }
            if (checked.status === "packing") result = checked;
          }
        }
      } else {
        for (let index = moves.length - 1; index >= 0; index--) flip(...moves[index]);
      }

      if (iteration > 0 && iteration % 1000 === 0) {
        graph.xOrder.sort((a, b) =>
          current.x.origin[a] + half[a] / 2 - current.x.origin[b] - half[b] / 2 || a - b);
        graph.yOrder.sort((a, b) =>
          current.y.origin[a] + half[a] / 2 - current.y.origin[b] - half[b] / 2 || a - b);
        ranks();
      }
      if (iteration > 0 && iteration % 4000 === 0 && random() < 0.65) {
        graph = copyGraph(best.graph);
        ranks();
        current = measure();
      }
    }
    return { side, seed: options.seed ?? 1, iterations: iteration, accepted, best,
      improvements, lpCalls, lpStatuses, examples, result };
  }

  return { search };
};

export const orderingSearch = makeOrderingSearch(fixedOrderLp);
