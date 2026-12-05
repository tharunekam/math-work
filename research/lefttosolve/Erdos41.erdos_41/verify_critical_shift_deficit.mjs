// Exhaustive finite checks for CriticalSharedShiftDeficit.md.

function greedyPrefix(size) {
  const values = [];
  for (let n = 0; values.length < size; n++) {
    const trial = [...values, n];
    const sums = new Set();
    let unique = true;
    for (let i = 0; i < trial.length && unique; i++) {
      for (let j = i; j < trial.length && unique; j++) {
        for (let k = j; k < trial.length; k++) {
          const sum = trial[i] + trial[j] + trial[k];
          if (sums.has(sum)) { unique = false; break; }
          sums.add(sum);
        }
      }
    }
    if (unique) values.push(n);
  }
  return values;
}

function checkColoring(colors) {
  const points = colors.flat();
  const m = colors[0].length;
  const singleDifferences = new Set(points.flatMap(x => points.map(y => x - y)));
  const spans = colors.map(color => Math.max(...color) - Math.min(...color));
  const diameter = Math.max(...spans);
  const records = new Map();
  for (const [left, right] of [[0, 1], [1, 2], [2, 0]]) {
    const sums = colors[left].flatMap(x => colors[right].map(y => x + y));
    for (const high of sums) {
      for (const low of sums) {
        const shift = high - low;
        if (shift <= 0 || singleDifferences.has(shift)) continue;
        const counts = records.get(shift) ?? [0, 0, 0, 0];
        counts[left]++;
        counts[right]++;
        counts[3]++;
        records.set(shift, counts);
      }
    }
  }
  function endpointBudget(vertices, span) {
    let loss = 0;
    for (let j = 1; j <= vertices; j++) {
      loss += j + j * (j * (j - 1) / 2) - 1;
    }
    return 3 * vertices * span - 2 * loss;
  }
  let positiveCorrections = 0;
  for (const [displacement, counts] of records) {
    const total = counts[3];
    let budget = 0;
    for (let i = 0; i < 3; i++) {
      const used = counts[i];
      const unused = m - used;
      budget += Math.min(endpointBudget(used, spans[i]), endpointBudget(unused, spans[i]));
    }
    if (3 * total * displacement > budget) throw new Error("Endpoint-packing loss fails");
    const d = BigInt(diameter);
    const t = BigInt(displacement);
    const size = BigInt(m);
    const denominator = 2n * d + t;
    if (4n * BigInt(total) * denominator ** 5n
        > (12n * d + 1n) * size * denominator ** 4n - size ** 4n * t ** 4n) {
      throw new Error("Normalized critical-density inequality fails");
    }
    if (size ** 3n * t ** 4n > denominator ** 4n) positiveCorrections++;
  }
  return { shifts: records.size, positiveCorrections };
}

function checkAllColorings(points, size) {
  const colors = [[], [], []];
  let colorings = 0;
  let shifts = 0;
  let strictGains = 0;
  function assign(index) {
    if (index === points.length) {
      const counts = checkColoring(colors);
      colorings++;
      shifts += counts.shifts;
      strictGains += counts.positiveCorrections;
      return;
    }
    for (const color of colors) {
      if (color.length >= size) continue;
      color.push(points[index]);
      assign(index + 1);
      color.pop();
    }
  }
  assign(0);
  return { size, colorings, shifts, strictGains };
}

const prefix = greedyPrefix(12);
console.log(JSON.stringify({ prefix }));
for (const size of [2, 3, 4]) {
  console.log(JSON.stringify(checkAllColorings(prefix.slice(0, 3 * size), size)));
}
