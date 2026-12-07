export const createGapDifferenceSolver = () => {
  function solve(data, positive) {
    const count = data.count;
    const zero = count;
    const edges = [];
    function add(from, to, weight, reason) {
      edges.push({ from, to, weight, reason });
    }
    function dimensionBound(dimension, bound, upper, reason) {
      let from = zero;
      let to = zero;
      for (let column = 0; column < count; column++) {
        const coefficient = dimension.coefficients[column];
        if (coefficient === -1) from = column;
        else if (coefficient === 1) to = column;
        else if (coefficient !== 0) throw new Error("non-difference dimension");
      }
      if (upper) add(to, from, dimension.constant - bound, reason);
      else add(from, to, bound - dimension.constant, reason);
    }
    for (let column = 0; column < count; column++) {
      add(zero, column, 0, { kind: "coordinate_lower", column });
      add(column, zero, -data.side, { kind: "coordinate_upper", column });
    }
    for (let index = 0; index < data.rectangles.length; index++) {
      for (const [axis, dimension] of [["x", data.widths[index]], ["y", data.heights[index]]]) {
        dimensionBound(dimension, 0, false, { kind: "nonnegative_dimension", index, axis });
      }
    }
    for (const [index, label] of positive) {
      for (const [axis, dimension] of [["x", data.widths[index]], ["y", data.heights[index]]]) {
        dimensionBound(dimension, label, false, { kind: "tile_lower", index, label, axis });
        dimensionBound(dimension, label + 1, true, { kind: "tile_upper", index, label, axis });
      }
    }
    const distance = Array(count + 1).fill(0);
    const predecessor = Array(count + 1).fill(-1);
    let changed = -1;
    for (let round = 0; round <= count; round++) {
      changed = -1;
      for (let index = 0; index < edges.length; index++) {
        const edge = edges[index];
        const candidate = distance[edge.from] + edge.weight;
        if (candidate > distance[edge.to]) {
          distance[edge.to] = candidate;
          predecessor[edge.to] = index;
          changed = edge.to;
        }
      }
      if (changed === -1) {
        const values = distance.slice(0, count).map(value => value - distance[zero]);
        for (const edge of edges) {
          if (distance[edge.to] < distance[edge.from] + edge.weight) {
            throw new Error("invalid feasible potential");
          }
        }
        return { status: "feasible_difference_bounds", rounds: round + 1, values };
      }
    }
    let vertex = changed;
    for (let step = 0; step <= count; step++) {
      const previous = predecessor[vertex];
      if (previous < 0) throw new Error("cycle predecessor missing");
      vertex = edges[previous].from;
    }
    const first = vertex;
    const cycle = [];
    do {
      const index = predecessor[vertex];
      if (index < 0) throw new Error("cycle edge missing");
      cycle.push(edges[index]);
      vertex = edges[index].from;
      if (cycle.length > count + 1) throw new Error("cycle did not close");
    } while (vertex !== first);
    cycle.reverse();
    const excess = cycle.reduce((sum, edge) => sum + edge.weight, 0);
    for (let index = 0; index < cycle.length; index++) {
      if (cycle[index].to !== cycle[(index + 1) % cycle.length].from) {
        throw new Error("cycle adjacency mismatch");
      }
    }
    if (excess <= 0) throw new Error("cycle weight is not positive");
    return { status: "positive_cycle", excess, cycle };
  }
  return { solve };
};
