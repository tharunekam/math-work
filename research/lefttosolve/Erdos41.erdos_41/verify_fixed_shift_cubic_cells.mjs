// Exact small-shift witnesses for CriticalFixedShiftCells.md.

function verifyCells(prime, length, maxShift, copies) {
  for (let d = 2; d * d <= prime; d++) if (prime % d === 0) throw new Error("Nonprime modulus");
  const roots = Array(prime).fill(0);
  for (let x = 1; x < prime; x++) roots[x * x % prime] = x;
  const nonsquare = roots.findIndex((v, i) => i > 0 && v === 0);
  let best = [], step = 0;
  for (const candidate of [1, nonsquare]) {
    const starts = [];
    let firstAllowed = maxShift + 1;
    for (let a = firstAllowed; a + length + maxShift < prime; a++) {
      if (a < firstAllowed) continue;
      let valid = true;
      for (let j = 0; j <= length; j++) {
        if (!roots[(candidate * (a + j)) % prime]) { valid = false; break; }
      }
      if (valid) {
        starts.push(a);
        firstAllowed = a + length + maxShift + 1;
      }
    }
    if (starts.length > best.length) { best = starts; step = candidate; }
  }
  if (best.length < 3 * copies) throw new Error("Fewer than three disjoint chains per copy");
  let inverse = 1;
  while (2 * step * inverse % prime !== 1) inverse++;
  const base = BigInt(16 * prime + 16);
  const encode = vector => vector.reduceRight((s, x) => s * base + BigInt(2 * prime + x), 0n);
  const colors = [[], [], []];
  for (let index = 0; index < 3 * copies; index++) {
    const left = index % 3, right = (left + 1) % 3;
    for (let j = 0; j <= length; j++) {
      const cell = best[index] + j, x = roots[step * cell % prime];
      const square = x * x % prime;
      const vector = [square * inverse % prime, x, square * x % prime];
      colors[left].push(encode(vector));
      colors[right].push(encode([cell - vector[0], -vector[1], -vector[2]]));
    }
  }
  const points = colors.flat(), pointSet = new Set(points), triples = new Set(), rows = new Map();
  const size = 2 * (length + 1) * copies;
  if (pointSet.size !== 3 * size || colors.some(color => color.length !== size)) throw new Error("Point cardinality");
  for (let i = 0; i < points.length; i++) {
    for (let j = i; j < points.length; j++) {
      for (let k = j; k < points.length; k++) {
        const s = points[i] + points[j] + points[k];
        if (triples.has(s)) throw new Error("Integer triple-sum collision");
        triples.add(s);
      }
    }
  }
  for (const x of colors[0]) for (const y of colors[1]) for (const z of colors[2]) rows.set(x + y + z, [x, y, z]);
  const shifts = [];
  for (let t = 1; t <= maxShift; t++) {
    const displacement = BigInt(t);
    if (points.some(x => pointSet.has(x + displacement))) throw new Error("Single-vertex difference");
    let shared = 0;
    for (const [s, row] of rows) {
      const other = rows.get(s + displacement);
      if (other && row.some((x, i) => x === other[i])) shared++;
    }
    if (shared !== 3 * copies * (length + 1 - t) * size) throw new Error("Shared-vertex count");
    shifts.push(shared);
  }
  return {prime, length, maxShift, copies, step, availableChains: best.length, size,
    unorderedTriples: triples.size, sharedByShift: shifts};
}

const cases = [[211,2,2,2],[1009,4,3,2],[4001,6,4,2],[10007,8,5,1],[65537,10,6,1]];
for (const parameters of cases) console.log(JSON.stringify(verifyCells(...parameters)));
