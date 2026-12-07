export const fixedOrderLp = (() => {
  const tolerance = 1e-8;

  function feasible(coefficients, bounds, variables, pivotLimit = 20000) {
    const constraints = bounds.length;
    const basic = Array.from({ length: constraints }, (_, index) => variables + index);
    const nonbasic = Array.from({ length: variables + 1 }, (_, index) => index);
    nonbasic[variables] = -1;
    const table = Array.from({ length: constraints + 2 },
      () => new Float64Array(variables + 2));
    for (let row = 0; row < constraints; row++) {
      for (let column = 0; column < variables; column++) table[row][column] = coefficients[row][column];
      table[row][variables] = -1;
      table[row][variables + 1] = bounds[row];
    }
    table[constraints + 1][variables] = 1;
    let pivots = 0;

    function pivot(row, column) {
      const reciprocal = 1 / table[row][column];
      for (let i = 0; i < constraints + 2; i++) {
        if (i === row || table[i][column] === 0) continue;
        const factor = table[i][column] * reciprocal;
        for (let j = 0; j < variables + 2; j++) {
          if (j !== column) table[i][j] -= table[row][j] * factor;
        }
      }
      for (let j = 0; j < variables + 2; j++) {
        if (j !== column) table[row][j] *= reciprocal;
      }
      for (let i = 0; i < constraints + 2; i++) {
        if (i !== row) table[i][column] *= -reciprocal;
      }
      table[row][column] = reciprocal;
      [basic[row], nonbasic[column]] = [nonbasic[column], basic[row]];
      pivots++;
    }

    function optimize(phase) {
      const objective = phase === 1 ? constraints + 1 : constraints;
      while (pivots < pivotLimit) {
        let entering = -1;
        for (let column = 0; column <= variables; column++) {
          if (phase === 2 && nonbasic[column] === -1) continue;
          if (entering === -1 || table[objective][column] < table[objective][entering] - tolerance ||
              (Math.abs(table[objective][column] - table[objective][entering]) <= tolerance &&
               nonbasic[column] < nonbasic[entering])) entering = column;
        }
        if (table[objective][entering] >= -tolerance) return "optimal";
        let leaving = -1;
        for (let row = 0; row < constraints; row++) {
          if (table[row][entering] <= tolerance) continue;
          if (leaving === -1) { leaving = row; continue; }
          const candidate = table[row][variables + 1] / table[row][entering];
          const current = table[leaving][variables + 1] / table[leaving][entering];
          if (candidate < current - tolerance ||
              (Math.abs(candidate - current) <= tolerance && basic[row] < basic[leaving])) leaving = row;
        }
        if (leaving === -1) return "unbounded";
        pivot(leaving, entering);
      }
      return "pivot_limit";
    }

    let lowest = 0;
    for (let row = 1; row < constraints; row++) {
      if (table[row][variables + 1] < table[lowest][variables + 1]) lowest = row;
    }
    if (constraints && table[lowest][variables + 1] < -tolerance) {
      pivot(lowest, variables);
      const firstPhase = optimize(1);
      if (firstPhase !== "optimal") return { status: firstPhase, pivots };
      if (Math.abs(table[constraints + 1][variables + 1]) > tolerance) {
        const dual = Array(constraints).fill(0);
        for (let column = 0; column <= variables; column++) {
          const slack = nonbasic[column] - variables;
          if (slack >= 0 && slack < constraints) dual[slack] = table[constraints + 1][column];
        }
        return { status: "infeasible", pivots, dual };
      }
      const artificialRow = basic.indexOf(-1);
      if (artificialRow !== -1) {
        let column = -1;
        for (let j = 0; j <= variables; j++) {
          if (Math.abs(table[artificialRow][j]) > tolerance &&
              (column === -1 || nonbasic[j] < nonbasic[column])) column = j;
        }
        if (column !== -1) pivot(artificialRow, column);
      }
    }
    const secondPhase = optimize(2);
    if (secondPhase !== "optimal") return { status: secondPhase, pivots };
    const point = Array(variables).fill(0);
    for (let row = 0; row < constraints; row++) {
      if (basic[row] >= 0 && basic[row] < variables) point[basic[row]] = table[row][variables + 1];
    }
    if (point.some(value => !Number.isFinite(value) || value < -tolerance)) {
      return { status: "numerical_failure", pivots };
    }
    for (let row = 0; row < constraints; row++) {
      const value = coefficients[row].reduce((sum, coefficient, index) => sum + coefficient * point[index], 0);
      if (value > bounds[row] + 1e-6) return { status: "numerical_failure", pivots };
    }
    return { status: "feasible", point, pivots };
  }

  function orderings(poses, noise, bias, random) {
    const count = poses.length;
    const centerX = poses.map(([, x, , width]) => x + width / 2);
    const centerY = poses.map(([, , y, , height]) => y + height / 2);
    const xOrder = Array.from({ length: count }, (_, index) => index)
      .sort((a, b) => centerX[a] - centerX[b] || a - b);
    const yOrder = Array.from({ length: count }, (_, index) => index)
      .sort((a, b) => centerY[a] - centerY[b] || a - b);
    const xEdges = Array.from({ length: count }, () => []);
    const yEdges = Array.from({ length: count }, () => []);
    for (let i = 0; i < count; i++) {
      for (let j = i + 1; j < count; j++) {
        const xBefore = centerX[i] <= centerX[j] ? i : j;
        const xAfter = xBefore === i ? j : i;
        const yBefore = centerY[i] <= centerY[j] ? i : j;
        const yAfter = yBefore === i ? j : i;
        const xViolation = poses[xBefore][1] + poses[xBefore][3] - poses[xAfter][1];
        const yViolation = poses[yBefore][2] + poses[yBefore][4] - poses[yAfter][2];
        if (xViolation - yViolation + bias + noise * (random() - 0.5) <= 0) {
          xEdges[xBefore].push(xAfter);
        } else yEdges[yBefore].push(yAfter);
      }
    }
    return { xEdges, yEdges, xOrder, yOrder };
  }

  function longest(edges, order, weights) {
    const origin = Array(weights.length).fill(0);
    const predecessor = Array(weights.length).fill(-1);
    let end = order[0];
    for (const index of order) {
      if (origin[index] + weights[index] > origin[end] + weights[end]) end = index;
      for (const next of edges[index]) {
        const candidate = origin[index] + weights[index];
        if (candidate > origin[next]) {
          origin[next] = candidate;
          predecessor[next] = index;
        }
      }
    }
    for (const index of order) {
      if (origin[index] + weights[index] > origin[end] + weights[end]) end = index;
    }
    const path = [];
    for (let index = end; index !== -1; index = predecessor[index]) path.push(index);
    return { origin, extent: origin[end] + weights[end], path: path.reverse() };
  }

  function solve(side, poses, options = {}) {
    const labels = poses.map(tile => tile[0]);
    const count = labels.length;
    if (!count || new Set(labels).size !== count ||
        labels.reduce((sum, label) => sum + label * (label + 1), 0) !== side * side) {
      throw new Error("invalid complete inventory");
    }
    for (const [label, x, y, width, height] of poses) {
      if (![label, x, y, width, height].every(Number.isInteger) || label <= 0 ||
          x < 0 || y < 0 || x + width > side || y + height > side ||
          Math.min(width, height) !== label || Math.max(width, height) !== label + 1) {
        throw new Error("invalid starting rectangle");
      }
    }
    let randomState = (options.seed ?? 1) >>> 0;
    const random = () => {
      randomState = (Math.imul(randomState, 1664525) + 1013904223) >>> 0;
      return randomState / 4294967296;
    };
    const graph = options.graph ?? orderings(poses, options.noise ?? 0, options.bias ?? 0, random);
    const minimumX = longest(graph.xEdges, graph.xOrder, labels);
    const minimumY = longest(graph.yEdges, graph.yOrder, labels);
    if (minimumX.extent > side || minimumY.extent > side) {
      return { status: "minimum_path_too_long", minimumX: minimumX.extent,
        minimumY: minimumY.extent, graph, cuts: [], pivots: 0 };
    }
    const coefficients = [];
    const bounds = [];
    const cuts = [];
    const seen = new Set();
    for (let index = 0; index < count; index++) {
      const row = Array(count).fill(0);
      row[index] = 1;
      coefficients.push(row);
      bounds.push(1);
    }
    let parameters = options.initialParameters ?? poses.map(tile => tile[3] - tile[0]);
    let pivots = 0;
    for (let iteration = 0; iteration <= (options.cutLimit ?? 256); iteration++) {
      const widths = labels.map((label, index) => label + parameters[index]);
      const heights = labels.map((label, index) => label + 1 - parameters[index]);
      const x = longest(graph.xEdges, graph.xOrder, widths);
      const y = longest(graph.yEdges, graph.yOrder, heights);
      if (x.extent <= side + 1e-7 && y.extent <= side + 1e-7) {
        if (parameters.some(value => Math.abs(value - Math.round(value)) > 1e-5)) {
          return { status: "fractional_area_diagnostic", parameters, xExtent: x.extent,
            yExtent: y.extent, graph, cuts, pivots };
        }
        const integer = parameters.map(value => Math.round(value));
        const exactX = longest(graph.xEdges, graph.xOrder, labels.map((label, index) => label + integer[index]));
        const exactY = longest(graph.yEdges, graph.yOrder, labels.map((label, index) => label + 1 - integer[index]));
        if (integer.some(value => value !== 0 && value !== 1) || exactX.extent > side || exactY.extent > side) {
          return { status: "rounding_diagnostic", parameters, graph, cuts, pivots };
        }
        const tiles = labels.map((label, index) =>
          [label, exactX.origin[index], exactY.origin[index],
            label + integer[index], label + 1 - integer[index]]);
        return { status: "packing", tiles, orientations: integer, graph, cuts, pivots };
      }
      let added = 0;
      for (const [axis, result] of [["x", x], ["y", y]]) {
        if (result.extent <= side + 1e-7) continue;
        const key = axis + ":" + result.path.slice().sort((a, b) => a - b).join(",");
        if (seen.has(key)) continue;
        seen.add(key);
        const row = Array(count).fill(0);
        for (const index of result.path) row[index] = axis === "x" ? 1 : -1;
        const base = result.path.reduce((sum, index) => sum + labels[index] + (axis === "y" ? 1 : 0), 0);
        coefficients.push(row);
        bounds.push(side - base);
        cuts.push({ axis, path: result.path.map(index => labels[index]), bound: side - base });
        added++;
      }
      if (!added) return { status: "duplicate_cut_diagnostic", parameters, graph, cuts, pivots };
      const lp = feasible(coefficients, bounds, count);
      pivots += lp.pivots;
      if (lp.status !== "feasible") return { status: "numerical_lp_" + lp.status, graph, cuts, pivots };
      parameters = lp.point.map(value => Math.max(0, Math.min(1, value)));
    }
    return { status: "cut_limit", graph, cuts, pivots };
  }

  return { feasible, orderings, longest, solve };
})();
