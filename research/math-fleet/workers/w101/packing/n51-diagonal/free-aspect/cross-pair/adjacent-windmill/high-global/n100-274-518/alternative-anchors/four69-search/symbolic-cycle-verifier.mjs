export default (data, target, cut) => {
  if (cut.kind !== "difference_cycle") throw new Error("unsupported certificate kind");
  const coordinate = Array(data.count).fill(0);
  const labels = Array(data.tiles.length + 1).fill(0);
  let constant = 0;
  for (const edge of cut.certificate.cycle) {
    const reason = edge.reason;
    const row = Array(data.count).fill(0);
    let offset = 0;
    if (reason.kind === "coordinate_lower") {
      row[reason.column] = 1;
    } else if (reason.kind === "coordinate_upper") {
      row[reason.column] = -1;
      offset = data.side;
    } else {
      const index = reason.index;
      const dimension = reason.axis === "x" ? 2 : reason.axis === "y" ? 3 : -1;
      if (dimension < 0 || index < 0 || index >= data.rectangles.length) throw new Error("bad dimension");
      const point = Array(data.count).fill(0);
      offset = data.coordinates(index, point)[dimension];
      for (let column = 0; column < data.count; column++) {
        point[column] = 1;
        row[column] = data.coordinates(index, point)[dimension] - offset;
        point[column] = 0;
      }
      if (reason.kind !== "nonnegative_dimension") {
        const slot = index < data.tiles.length ? index :
          index === data.tiles.length + target ? data.tiles.length : -1;
        if (slot < 0) throw new Error("unassigned positive dimension");
        if (reason.kind === "tile_lower") {
          labels[slot]--;
        } else if (reason.kind === "tile_upper") {
          labels[slot]++;
          offset = 1 - offset;
          for (let column = 0; column < data.count; column++) row[column] *= -1;
        } else throw new Error("bad inequality kind");
      }
    }
    for (let column = 0; column < data.count; column++) coordinate[column] += row[column];
    constant += offset;
  }
  if (coordinate.some(value => value !== 0)) throw new Error("coordinate terms do not cancel");
  function gcd(a, b) {
    a = Math.abs(a);
    b = Math.abs(b);
    while (b) { const next = a % b; a = b; b = next; }
    return a;
  }
  let divisor = Math.abs(constant);
  for (const value of labels) divisor = gcd(divisor, value);
  if (!divisor || -constant / divisor !== cut.constant ||
      labels.some((value, index) => -value / divisor !== cut.coefficients[index])) {
    throw new Error("necessary label inequality differs from coordinate sum");
  }
  return { inequalities: cut.certificate.cycle.length, divisor };
};
