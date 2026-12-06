
export const geometricBounds = [[4, 3], [12, 8], [18, 11], [24, 14]];

export function geometricRows(bounds = geometricBounds, half = 45) {
  const result = [];
  for (const [width, capacity] of bounds) {
    for (let step = 1; (width - 1) * step < 2 * half; step++) {
      for (let start = 0; start + (width - 1) * step < 2 * half; start++) {
        const points = Array.from({length: width}, (_, i) => start + i * step);
        if (points.at(-1) >= half) result.push({points, capacity});
      }
    }
  }
  return result;
}


function maximizeNonnegative(matrix, limits, objective) {
  const rows = limits.length;
  const columns = objective.length;
  const stride = columns + 1;
  const table = matrix.map((row, i) => {
    const values = new Float64Array(stride);
    values.set(row);
    values[columns] = limits[i];
    return values;
  });
  table.push(Float64Array.from([...objective.map(value => -value), 0]));
  const basic = Int32Array.from({length: rows}, (_, i) => columns + i);
  const nonbasic = Int32Array.from({length: columns}, (_, i) => i);
  const tolerance = 1e-8;
  let pivots = 0;
  while (true) {
    let entering = -1;
    for (let j = 0; j < columns; j++) {
      if (table[rows][j] < -tolerance &&
          (entering < 0 || nonbasic[j] < nonbasic[entering])) entering = j;
    }
    if (entering < 0) break;
    let leaving = -1;
    for (let i = 0; i < rows; i++) {
      if (table[i][entering] <= tolerance) continue;
      if (leaving < 0) {
        leaving = i;
        continue;
      }
      const ratio = table[i][columns] / table[i][entering];
      const best = table[leaving][columns] / table[leaving][entering];
      if (ratio < best - tolerance ||
          (Math.abs(ratio-best) <= tolerance && basic[i] < basic[leaving])) leaving = i;
    }
    if (leaving < 0) throw Error("unexpected unbounded relaxation");
    if (++pivots > 5000) throw Error("simplex pivot limit");
    const pivot = table[leaving];
    const inverse = 1 / pivot[entering];
    for (let i = 0; i <= rows; i++) {
      if (i === leaving) continue;
      const row = table[i];
      const factor = row[entering] * inverse;
      for (let j = 0; j < stride; j++) {
        if (j !== entering) row[j] -= pivot[j] * factor;
      }
      row[entering] = -factor;
    }
    for (let j = 0; j < stride; j++) {
      if (j !== entering) pivot[j] *= inverse;
    }
    pivot[entering] = inverse;
    const previous = basic[leaving];
    basic[leaving] = nonbasic[entering];
    nonbasic[entering] = previous;
  }
  const dual = new Float64Array(rows);
  const primal = new Float64Array(columns);
  for (let j = 0; j < columns; j++) {
    if (nonbasic[j] >= columns) dual[nonbasic[j]-columns] = table[rows][j];
  }
  for (let i = 0; i < rows; i++) {
    if (basic[i] < columns) primal[basic[i]] = table[i][columns];
  }
  return {value: table[rows][columns], dual, primal, pivots};
}


export function dualCertificate(rows, chosen, banned, population, half = 45, splitProposal = null) {
  const residuals = [];
  const mandatory = [];
  const forced = new Set();
  for (let index = 0; index < rows.length; index++) {
    const row = rows[index];
    let capacity = row.capacity;
    const sites = [];
    for (const point of row.points) {
      if (chosen.has(point)) capacity--;
      else if (!banned.has(point)) sites.push(point);
    }
    if (capacity < 0) return ["l", 0, [index]];
    if (capacity === 0) {
      if (sites.some(point => !forced.has(point))) {
        mandatory.push(index);
        for (const point of sites) forced.add(point);
      }
    } else {
      residuals.push({capacity, sites, origin: index});
    }
  }

  const candidates = new Map();
  for (const row of residuals) {
    const sites = row.sites.filter(point => !forced.has(point));
    if (row.capacity >= sites.length) continue;
    const key = sites.join(",");
    const previous = candidates.get(key);
    if (!previous || row.capacity < previous.capacity) {
      candidates.set(key, {...row, sites});
    }
  }
  const options = [...candidates.values()];
  const available = [];
  for (let point = half; point < 2 * half; point++) {
    if (!chosen.has(point) && !banned.has(point) && !forced.has(point)) {
      available.push(point);
    }
  }
  const selected = chosen.size - population;
  const limit = 40 - population;
  if (available.length === 0) {
    return selected <= limit ? ["l", 1, mandatory] : null;
  }

  const matrix = options.map(row => available.map(point => row.sites.includes(point) ? 1 : 0));
  const bounds = options.map(row => row.capacity);
  for (let index = 0; index < available.length; index++) {
    matrix.push(available.map((_, other) => index === other ? 1 : 0));
    bounds.push(1);
  }
  const optimum = maximizeNonnegative(matrix, bounds, available.map(() => 1));
  if (selected + optimum.value >= limit + 1 - 1e-7) {
    if (splitProposal) {
      let best = -1;
      let distance = Infinity;
      for (let i = 0; i < available.length; i++) {
        const value = optimum.primal[i];
        if (value > 1e-7 && value < 1 - 1e-7 && Math.abs(value - 0.5) < distance) {
          best = i;
          distance = Math.abs(value - 0.5);
        }
      }
      if (best >= 0) splitProposal.point = available[best];
    }
    return null;
  }

  // Every emitted certificate is checked in integer arithmetic below.
  // The floating-point solution supplies only a proposed list of weights.
  for (const denominator of [1, 2, 3, 4, 6, 8, 12, 24, 120, 1000, 10000, 1000000]) {
    const weightedRows = mandatory.map(index => [index, denominator]);
    const coverage = new Float64Array(available.length);
    let cost = 0;
    for (let index = 0; index < options.length; index++) {
      const weight = Math.max(0, Math.ceil(optimum.dual[index] * denominator - 1e-7));
      if (weight === 0) continue;
      if (!Number.isSafeInteger(weight)) throw Error("weight exceeds the exact integer range");
      weightedRows.push([options[index].origin, weight]);
      cost += weight * bounds[index];
      for (let point = 0; point < available.length; point++) {
        coverage[point] += weight * matrix[index][point];
      }
    }
    let deficit = 0;
    for (const covered of coverage) deficit += Math.max(0, denominator - covered);
    if (![cost, deficit].every(Number.isSafeInteger)) throw Error("objective exceeds the exact integer range");
    if (selected * denominator + cost + deficit < (limit + 1) * denominator) {
      return ["r", denominator, weightedRows];
    }
  }
  return null;
}

export function compressCertificate(rows, mask, original, population) {
  if (!Number.isSafeInteger(mask) || mask < 0 || mask >= 2 ** 45) throw Error("invalid prefix");
  const chosen = new Set();
  const banned = new Set();
  for (let point = 0; point < 45; point++) {
    const collection = Math.floor(mask / 2 ** point) % 2 ? chosen : banned;
    collection.add(point);
  }
  if (chosen.size !== population) throw Error("wrong prefix population");

  function prune(tree, yes, no) {
    if (tree[0] === "l") return tree;
    const replacement = dualCertificate(rows, yes, no, population);
    if (replacement) return replacement;
    if (tree[0] !== "s" || !Number.isInteger(tree[1]) || tree[1] < 0 || tree[1] >= 45) {
      throw Error("invalid original split");
    }
    const site = 45 + tree[1];
    if (yes.has(site) || no.has(site)) throw Error("repeated original split");
    const positive = new Set(yes);
    const negative = new Set(no);
    positive.add(site);
    negative.add(site);
    return ["s", tree[1], prune(tree[2], positive, no), prune(tree[3], yes, negative)];
  }
  return prune(original, chosen, banned);
}
