// Exact finite-field and integer spine checks for CriticalStaircaseExtremizers.md.

function spineFamilies(prime, length) {
  const inverse = Array(prime).fill(0);
  inverse[1] = 1;
  for (let a = 2; a < prime; a++) inverse[a] = prime - Math.floor(prime / a) * inverse[prime % a] % prime;
  const roots = Array.from({length: prime}, () => []);
  for (let x = 1; x < prime; x++) roots[(x + inverse[x]) % prime].push(x);
  const next = Array.from({length: prime}, () => []);
  for (let z = 0; z < prime - 1; z++) {
    const denominator = inverse[z + 1];
    const negative = (denominator + prime - 1) % prime;
    for (const y of roots[(z + denominator) % prime]) {
      const positive = inverse[y];
      if (new Set([z, negative, y, positive]).size === 4) next[z].push([y, negative, positive]);
    }
  }
  const occupied = new Set(), matching = [];
  let configurations = 0;
  function visit(z, rows, used) {
    if (rows.length === length) {
      configurations++;
      if ([...used].some(x => occupied.has(x))) return;
      for (const x of used) occupied.add(x);
      matching.push(rows);
      return;
    }
    for (const [y, negative, positive] of next[z]) {
      const added = [y, negative, positive];
      if (added.some(x => used.has(x))) continue;
      visit(y, [...rows, [z, negative, y, positive]], new Set([...used, ...added]));
    }
  }
  for (let z = 0; z < prime; z++) visit(z, [], new Set([z]));
  return {configurations, matching};
}

function verifyLift(prime, length, copies, family) {
  const { configurations, matching } = family(prime, length);
  if (matching.length < 3 * copies) throw new Error("Insufficient disjoint spine families");
  const base = BigInt(16 * prime + 16);
  const targetVector = [1, -1, -2];
  const encode = vector => vector.reduceRight((value, x) => value * base + BigInt(x), 0n);
  const moment = x => [x, x * x % prime, (x * x % prime) * x % prime];
  const lowValue = vector => encode(vector.map(x => x + 2 * prime));
  const targetLow = encode(targetVector);
  const macroSpan = 4 * length * (length + 1), increment = 4 * length + 3;
  const colorRows = [[], [], []];
  for (let i = 0; i < 3 * copies; i++) {
    const core = i % 3, auxiliary = (core + 1) % 3;
    const spine = matching[i];
    colorRows[core].push({low: lowValue(moment(spine[0][0])), high: 0});
    for (let j = 0; j < spine.length; j++) {
      const [z, neg, y, pos] = spine[j];
      const zVector = moment(z), nVector = moment(neg), yVector = moment(y), pVector = moment(pos);
      const lifted = targetVector.map((t, d) => t + zVector[d] + nVector[d] - yVector[d]);
      if (lifted.some((x, d) => (x - pVector[d]) % prime !== 0)) throw new Error("Moment identity");
      colorRows[core].push({low: lowValue(yVector), high: (j + 1) * increment});
      colorRows[auxiliary].push({low: lowValue(nVector), high: 0}, {low: lowValue(lifted), high: macroSpan});
    }
  }
  const max = xs => xs.reduce((a, b) => a > b ? a : b);
  const min = xs => xs.reduce((a, b) => a < b ? a : b);
  const lows = colorRows.flat().map(row => row.low);
  const spread = max(lows) - min(lows);
  const separation = 4096n * (spread + (targetLow < 0n ? -targetLow : targetLow) + 1n);
  const colors = colorRows.map(rows => rows.map(row => 64n * (row.low + separation * BigInt(row.high))));
  const shift = 64n * (targetLow + separation * BigInt(macroSpan + increment));
  const denominator = BigInt(2 * length * (length + 1));
  const numerator = denominator + BigInt(2 * length + 1);
  const desiredSpan = shift * denominator / numerator;
  for (let i = 0; i < 3; i++) {
    const target = min(colors[i]) + desiredSpan;
    const residue = [1n, 4n, 13n][i];
    const extra = target + (residue - target % 64n + 64n) % 64n;
    if (extra <= max(colors[i])) throw new Error("The endpoint did not extend its color");
    colors[i].push(extra);
  }
  const points = colors.flat(), pointSet = new Set(points);
  const size = (3 * length + 1) * copies + 1;
  if (pointSet.size !== 3 * size || points.some(x => pointSet.has(x + shift))) throw new Error("Point count or shift");
  const diameter = max(colors.map(color => max(color) - min(color)));
  if (shift <= diameter || diameter / (shift - diameter) !== BigInt(length)) throw new Error("Wrong staircase step");
  const triples = new Set();
  for (let i = 0; i < points.length; i++) {
    for (let j = i; j < points.length; j++) {
      for (let k = j; k < points.length; k++) {
        const sum = points[i] + points[j] + points[k];
        if (triples.has(sum)) throw new Error("Lifted triple-sum uniqueness fails");
        triples.add(sum);
      }
    }
  }
  const colored = new Map();
  for (const x of colors[0]) for (const y of colors[1]) for (const z of colors[2]) colored.set(x + y + z, [x, y, z]);
  let shared = 0;
  for (const [sum, row] of colored) {
    const other = colored.get(sum + shift);
    if (other && row.some((x, i) => x === other[i])) shared++;
  }
  if (shared !== 3 * length * copies * size) throw new Error("Incorrect shared count");
  return {prime, length, copies, fieldConfigurations: configurations, disjointSpines: matching.length,
    size, unorderedTriples: triples.size, shared};
}

const cases = [[101,1,2],[503,2,2],[503,3,2],[1009,4,2],[2003,5,2],[4001,6,2]];
for (const parameters of cases) {
  console.log(JSON.stringify(verifyLift(...parameters, spineFamilies)));
}
