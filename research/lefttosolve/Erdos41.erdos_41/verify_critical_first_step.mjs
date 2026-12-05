// Compact sharpness check for CriticalFirstStepExtremizers.md.

function extractSeed(prime, displacement) {
  const base = 3 * prime;
  const values = Array.from({length: prime}, (_, x) =>
    x + base * (x * x % prime) + base * base * (x * x * x % prime));
  const records = [];
  function inspect(i, j, k, l) {
    const difference = values[i] + values[j] - values[k] - values[l];
    if (difference === displacement) records.push([i, j, k, l]);
    if (difference === -displacement) records.push([k, l, i, j]);
  }
  for (let i = 0; i < prime; i++) {
    for (let j = i + 1; j < prime; j++) {
      for (let k = j + 1; k < prime; k++) {
        for (let l = k + 1; l < prime; l++) {
          inspect(i, j, k, l);
          inspect(i, k, j, l);
          inspect(i, l, j, k);
        }
      }
    }
  }
  const occupied = new Set();
  const matching = [];
  for (const record of records) {
    if (record.some(x => occupied.has(x))) continue;
    for (const x of record) occupied.add(x);
    matching.push(record.map(i => BigInt(values[i])));
  }
  return {
    matching: matching.slice(0, 3 * Math.floor(matching.length / 3)),
    span: BigInt(Math.max(...values) - Math.min(...values))
  };
}

function criticalWitness(prime, seedShift, numerator, denominator) {
  const { matching, span } = extractSeed(prime, seedShift);
  if (matching.length < 3) throw new Error("The seed shift needs three disjoint records");
  const roles = Array.from({length: 3}, () => Array.from({length: 4}, () => []));
  for (let i = 0; i < matching.length; i++) {
    const core = i % 3, auxiliary = (core + 1) % 3;
    const [pc, pa, nc, na] = matching[i];
    roles[core][0].push(nc);
    roles[core][1].push(pc);
    roles[auxiliary][2].push(na);
    roles[auxiliary][3].push(pa);
  }
  const maximum = xs => xs.reduce((a, b) => a > b ? a : b);
  const minimum = xs => xs.reduce((a, b) => a < b ? a : b);
  const d = maximum(roles.map(color => maximum(color[1]) - minimum(color[0])));
  const a = BigInt(numerator), b = BigInt(denominator), t0 = BigInt(seedShift);
  const nearest = (x, y) => (x + y / 2n) / y;
  const abs = n => n < 0n ? -n : n;
  let lifts, displacement;
  for (let C = 16n; C <= 65536n; C *= 2n) {
    const V = C * span;
    const L = nearest(37n * (2n * b - a) * V, 101n * b);
    const W = nearest((a - b) * V + a * d - b * t0, b);
    const levels = [0n, V, L, L + W];
    if (L <= span || W <= span || V - (L + W) <= span) continue;
    const sums = [];
    for (let i = 0; i < 4; i++) for (let j = i; j < 4; j++) for (let k = j; k < 4; k++) {
      sums.push(levels[i] + levels[j] + levels[k]);
    }
    if (sums.some((x, i) => sums.slice(i + 1).some(y => abs(x - y) <= 3n * span))) continue;
    lifts = levels;
    displacement = t0 + V + W;
    break;
  }
  if (!lifts) throw new Error("The test did not separate all twenty macro role sums");
  const colors = roles.map(roleLists => roleLists.flatMap((xs, i) => xs.map(x => x + lifts[i])));
  const points = colors.flat(), size = colors[0].length, pointSet = new Set(points);
  const D = maximum(colors.map(xs => maximum(xs) - minimum(xs)));
  if (pointSet.size !== 3 * size || colors.some(xs => xs.length !== size)) throw new Error("Color sizes");
  if (pointSet.size && points.some(x => pointSet.has(x + displacement))) throw new Error("Single difference");
  if (D !== lifts[1] + d || 2n * abs(displacement * b - a * D) > b) throw new Error("Tuning fails");
  if (2n * displacement <= 3n * D || displacement >= 2n * D) throw new Error("Wrong open step");
  const allSums = new Set();
  for (let i = 0; i < points.length; i++) {
    for (let j = i; j < points.length; j++) {
      for (let k = j; k < points.length; k++) {
        const s = points[i] + points[j] + points[k];
        if (allSums.has(s)) throw new Error("B3 fails for the lifted integers");
        allSums.add(s);
      }
    }
  }
  const rows = new Map();
  for (const x of colors[0]) for (const y of colors[1]) for (const z of colors[2]) {
    rows.set(x + y + z, [x, y, z]);
  }
  let shared = 0;
  for (const [s, row] of rows) {
    const partner = rows.get(s + displacement);
    if (partner && row.some((x, i) => x === partner[i])) shared++;
  }
  if (4 * shared !== 3 * size * size) throw new Error("First-step saturation fails");
  return {prime, seedShift, numerator, denominator, size, shared, triples: allSums.size,
    diameter: D.toString(), shift: displacement.toString()};
}

const cases = [[19,4,8,5],[31,51880,5,3],[43,117260,7,4],[53,954,9,5],[61,4026,11,6]];
for (const parameters of cases) console.log(JSON.stringify(criticalWitness(...parameters)));
