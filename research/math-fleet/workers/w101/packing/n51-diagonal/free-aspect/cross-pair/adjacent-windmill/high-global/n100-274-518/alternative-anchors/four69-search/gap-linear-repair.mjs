export const createGapLinearRepair = (gap, linear, certify = null) => {
  function addInequality(rows, bounds, dimensions, signs, upper, count) {
    const row = Array(count).fill(0);
    let bound = upper;
    for (let index = 0; index < dimensions.length; index++) {
      const dimension = dimensions[index];
      const sign = signs[index];
      bound -= sign * dimension.constant;
      for (let column = 0; column < count; column++) {
        row[column] += sign * dimension.coefficients[column];
      }
    }
    rows.push(row);
    bounds.push(bound);
  }

  function coordinatesForm(data, rectangle) {
    const values = Array(data.count).fill(0);
    const origin = data.coordinates(rectangle, values);
    const forms = origin.map(constant => ({ constant, coefficients: Array(data.count).fill(0) }));
    for (let column = 0; column < data.count; column++) {
      values[column] = 1;
      const changed = data.coordinates(rectangle, values);
      for (let field = 0; field < 4; field++) {
        forms[field].coefficients[column] = changed[field] - origin[field];
      }
      values[column] = 0;
    }
    return forms;
  }

  function prepare(side, tiles) {
    const data = gap.model(gap.partition(side, tiles));
    const forms = data.rectangles.map((_, index) => coordinatesForm(data, index));
    const separations = [];
    for (let first = 0; first < data.rectangles.length; first++) {
      const [x, y, width, height] = data.rectangles[first];
      for (let second = first + 1; second < data.rectangles.length; second++) {
        const [u, v, a, b] = data.rectangles[second];
        const choices = [
          { axis: 0, before: first, after: second, slack: u - x - width },
          { axis: 0, before: second, after: first, slack: x - u - a },
          { axis: 1, before: first, after: second, slack: v - y - height },
          { axis: 1, before: second, after: first, slack: y - v - b }
        ].filter(choice => choice.slack >= 0);
        if (!choices.length) throw new Error("source panels overlap");
        choices.sort((a, b) => b.slack - a.slack || a.axis - b.axis);
        const choice = choices[0];
        const before = forms[choice.before];
        const after = forms[choice.after];
        const position = choice.axis;
        const extent = choice.axis + 2;
        separations.push({
          ...choice,
          forms: [before[position], before[extent], after[position]]
        });
      }
    }
    return { ...data, forms, separations };
  }

  function solve(data, missing, target, options = {}) {
    if (target < 0 || target >= data.gaps.length) throw new Error("invalid gap target");
    const labels = [...data.tiles.map(tile => tile[0]), missing];
    if (new Set(labels).size !== labels.length ||
        labels.reduce((sum, label) => sum + label * (label + 1), 0) !== data.side ** 2) {
      throw new Error("inventory area or distinctness");
    }
    const count = data.count;
    const rows = [];
    const bounds = [];
    for (let column = 0; column < count; column++) {
      const row = Array(count).fill(0);
      row[column] = 1;
      rows.push(row);
      bounds.push(data.side);
    }
    const realCount = data.tiles.length;
    const positive = data.tiles.map((tile, index) => [index, tile[0]]);
    positive.push([realCount + target, missing]);
    for (const [index, label] of positive) {
      const width = data.widths[index];
      const height = data.heights[index];
      addInequality(rows, bounds, [width], [-1], -label, count);
      addInequality(rows, bounds, [height], [-1], -label, count);
      addInequality(rows, bounds, [width, height], [1, 1], 2 * label + 1, count);
      addInequality(rows, bounds, [width, height], [-1, -1], -(2 * label + 1), count);
    }
    for (let index = realCount; index < data.rectangles.length; index++) {
      addInequality(rows, bounds, [data.widths[index]], [-1], 0, count);
      addInequality(rows, bounds, [data.heights[index]], [-1], 0, count);
    }
    const added = new Set();
    let pivots = 0;
    let point = null;
    const rounds = options.rounds ?? 64;
    for (let iteration = 0; iteration < rounds; iteration++) {
      const answer = linear.feasible(rows, bounds, count, options.pivotLimit ?? 30000);
      pivots += answer.pivots;
      if (answer.status !== "feasible") {
        return { status: "numerical_lp_" + answer.status, target, iteration, pivots,
          variables: count, gaps: data.gaps.length, inequalities: rows.length, separationCuts: [...added],
          certificate: answer.status === "infeasible" && answer.dual && certify ?
            certify(rows, bounds, answer.dual, positive) : null };
      }
      point = answer.point;
      const candidate = data.rectangles.map((_, index) => data.coordinates(index, point));
      let violations = 0;
      for (let index = 0; index < data.separations.length; index++) {
        const separation = data.separations[index];
        const before = candidate[separation.before];
        const after = candidate[separation.after];
        if (before[separation.axis] + before[separation.axis + 2] <= after[separation.axis] + 1e-7) continue;
        if (added.has(index)) {
          return { status: "repeated_separation_diagnostic", target, iteration, pivots, point };
        }
        addInequality(rows, bounds, separation.forms, [1, 1, -1], 0, count);
        added.add(index);
        violations++;
      }
      if (violations) continue;
      const integerPoint = point.map(value => Math.round(value));
      const tiles = positive.map(([index, label]) => [label, ...data.coordinates(index, integerPoint)]);
      for (const [label, x, y, width, height] of tiles) {
        if (![x, y, width, height].every(Number.isInteger) || x < 0 || y < 0 ||
            x + width > data.side || y + height > data.side ||
            Math.min(width, height) !== label || Math.max(width, height) !== label + 1) {
          return { status: "rounding_diagnostic", target, iteration, pivots, point, candidate };
        }
      }
      for (let first = 0; first < tiles.length; first++) {
        const [, x, y, width, height] = tiles[first];
        for (let second = 0; second < first; second++) {
          const [, u, v, a, b] = tiles[second];
          if (x < u + a && u < x + width && y < v + b && v < y + height) {
            return { status: "integer_overlap_diagnostic", target, iteration, pivots, tiles };
          }
        }
      }
      return { status: "packing", target, iteration, pivots, variables: count,
        gaps: data.gaps.length, inequalities: rows.length, separationCuts: [...added], tiles };
    }
    return { status: "round_limit", target, pivots, point };
  }

  return { prepare, solve };
};
