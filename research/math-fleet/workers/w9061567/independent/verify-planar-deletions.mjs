// Run with Node.js: node verify-planar-deletions.mjs
// Each row describes the fifteen points (i, y[i]) for 0 <= i < 15.
const heights = [
  [-21,-9,-9,-10,-12,22,18,15,13,-1,-4,-8,-8,-12,-15],
  [25,25,26,28,-27,-17,-6,-2,8,17,4,1,15,20,24],
  [4,5,5,9,9,10,25,27,30,34,4,-27,-34,6,6],
];
const pins = [
  [6, 7, 8, 1], [7, 8, 9, 1], [5, 6, 7, 0], [8, 9, 10, 0],
  [2, 3, 4, 0], [11, 12, 13, 1], [7, 8, 10, 0], [4, 5, 6, 1],
];

function* subsets(size, choose, prefix = []) {
  if (choose === 0) {
    yield prefix;
    return;
  }
  const first = prefix.length ? prefix.at(-1) + 1 : 0;
  for (let i = first; i <= size - choose; ++i) {
    yield* subsets(size, choose - 1, [...prefix, i]);
  }
}

function transportedPins(omitted) {
  return pins
    .filter(([a, b, c]) => ![a, b, c].includes(omitted))
    .map(([a, b, c, s]) => [
      ...[a, b, c].map(i => i < omitted ? i : i - 1), s,
    ]);
}

function check(y) {
  const area = (a, b, c) => (b - a) * (y[c] - y[a]) - (c - a) * (y[b] - y[a]);
  const sign = (a, b, c) => Number(area(a, b, c) > 0);
  for (const [a, b, c] of subsets(15, 3)) {
    if (area(a, b, c) === 0) throw Error("collinear triple");
  }
  for (const q of subsets(15, 4)) {
    const values = [...subsets(4, 3)].map(t => sign(...t.map(i => q[i])));
    const changes = values.slice(1).filter((s, i) => s !== values[i]).length;
    if (changes > 1) throw Error("four-point packet");
  }

  let falseFive;
  for (const five of subsets(15, 5)) {
    const signs = [...subsets(5, 3)].map(t => sign(...t.map(i => five[i])));
    if (signs.every(s => s === 1)) throw Error("true monochromatic five-set");
    if (!falseFive && signs.every(s => s === 0)) falseFive = five;
  }
  if (!falseFive) throw Error("no false monochromatic five-set");

  // The convex hull of sorted points comprises their lower and upper chains.
  const hullCounts = [0, 0, 0, 0, 0, 0, 0];
  for (const six of subsets(15, 6)) {
    const lower = [], upper = [];
    for (const i of six) {
      while (lower.length >= 2 && area(lower.at(-2), lower.at(-1), i) < 0) lower.pop();
      while (upper.length >= 2 && area(upper.at(-2), upper.at(-1), i) > 0) upper.pop();
      lower.push(i);
      upper.push(i);
    }
    const size = lower.length + upper.length - 2;
    hullCounts[size]++;
    if (size === 6) throw Error("convex hexagon");
  }
  const deletions = [];
  for (let d = 0; d < 16; d++) {
    if (transportedPins(d).every(([a, b, c, t]) => sign(a, b, c) === t)) {
      deletions.push(d);
    }
  }
  return {deletions, falseFive, hullCounts: hullCounts.slice(3)};
}

const results = heights.map(check);
const covered = new Set(results.flatMap(r => r.deletions));
if (covered.size !== 16) throw Error("missing deletion");
for (const [d, e, triple] of [[0, 7, [4, 5, 6]], [0, 10, [4, 5, 6]], [7, 10, [7, 8, 9]]]) {
  const label = triple.join(",");
  const required = i => transportedPins(i).find(t => t.slice(0, 3).join(",") === label)?.[3];
  if (required(d) === undefined || required(e) === undefined || required(d) === required(e)) {
    throw Error("missing incompatibility");
  }
}
console.log(JSON.stringify(results, null, 2));
