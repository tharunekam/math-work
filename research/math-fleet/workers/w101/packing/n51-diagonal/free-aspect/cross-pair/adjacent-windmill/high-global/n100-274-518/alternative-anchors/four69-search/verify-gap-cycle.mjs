export const verifyGapCycle = (data, missing, target, certificate) => {
  const count = data.count;
  const total = Array(count).fill(0);
  let constant = 0;
  for (const edge of certificate.cycle) {
    const reason = edge.reason;
    const coefficients = Array(count).fill(0);
    let offset = 0;
    if (reason.kind === "coordinate_lower") {
      coefficients[reason.column] = 1;
    } else if (reason.kind === "coordinate_upper") {
      coefficients[reason.column] = -1;
      offset = data.side;
    } else {
      const index = reason.index;
      if (index < 0 || index >= data.rectangles.length) throw new Error("invalid rectangle");
      const dimension = reason.axis === "x" ? 2 : reason.axis === "y" ? 3 : -1;
      if (dimension < 0) throw new Error("invalid axis");
      const values = Array(count).fill(0);
      const base = data.coordinates(index, values)[dimension];
      offset = base;
      for (let column = 0; column < count; column++) {
        values[column] = 1;
        coefficients[column] = data.coordinates(index, values)[dimension] - base;
        values[column] = 0;
      }
      if (reason.kind !== "nonnegative_dimension") {
        const expected = index < data.tiles.length ? data.tiles[index][0] :
          index === data.tiles.length + target ? missing : undefined;
        if (expected !== reason.label) throw new Error("incorrect assigned label");
        if (reason.kind === "tile_lower") {
          offset -= expected;
        } else if (reason.kind === "tile_upper") {
          for (let column = 0; column < count; column++) coefficients[column] *= -1;
          offset = expected + 1 - offset;
        } else throw new Error("unknown inequality");
      }
    }
    const edgeCoefficients = Array(count).fill(0);
    if (edge.to < count) edgeCoefficients[edge.to]++;
    if (edge.from < count) edgeCoefficients[edge.from]--;
    if (edge.from < 0 || edge.from > count || edge.to < 0 || edge.to > count ||
        coefficients.some((value, column) => value !== edgeCoefficients[column]) ||
        offset !== -edge.weight) throw new Error("edge is not its claimed inequality");
    for (let column = 0; column < count; column++) total[column] += coefficients[column];
    constant += offset;
  }
  if (total.some(value => value !== 0) || constant >= 0 ||
      -constant !== certificate.excess) throw new Error("inequalities do not contradict");
  return { inequalities: certificate.cycle.length, excess: -constant };
};
