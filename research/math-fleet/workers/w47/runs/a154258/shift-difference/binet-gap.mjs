// Node.js 20 or later. A pair [a,b] represents a + b*phi.
function add(x, y) { return [x[0] + y[0], x[1] + y[1]]; }
function subtract(x, y) { return [x[0] - y[0], x[1] - y[1]]; }
function scale(x, n) { return [n * x[0], n * x[1]]; }
function timesRootFive(x) { return [2n * x[1] - x[0], 2n * x[0] + x[1]]; }
function sign(n) { return n > 0n ? 1 : n < 0n ? -1 : 0; }

// Twice the difference equals c + b*sqrt(5). If the summands have
// opposite signs, compare their squares. The result is exact.
function compare(x, y) {
  const [a, b] = subtract(x, y);
  const c = 2n * a + b;
  if (c === 0n) return sign(b);
  if (b === 0n || sign(c) === sign(b)) return sign(c);
  return sign(c) * sign(c * c - 5n * b * b);
}

const powers = [[1n, 0n]];
for (let i = 0; i < 32; i++) {
  const [a, b] = powers[0];
  powers.unshift([b - a, a]); // multiply by phi^{-1} = phi - 1
}
for (let i = 0; i < 43; i++) {
  const [a, b] = powers.at(-1);
  powers.push([b, a + b]); // multiply by phi
}
const allowed = [[0n, 0n], ...powers];
const dictionary = new Map();
for (const linear of allowed) {
  for (const square of allowed) {
    const element = add(timesRootFive(linear), square);
    dictionary.set(element.toString(), element);
  }
}
const sorted = [...dictionary.values()].sort(compare).map(x => scale(x, 1000n));
let greatestBelow;
let leastAbove;
for (const subtrahend of sorted) {
  const target = add(subtrahend, [7194n, 0n]);
  let low = 0;
  let high = sorted.length;
  while (low < high) {
    const mid = low + Math.floor((high - low) / 2);
    if (compare(sorted[mid], target) < 0) low = mid + 1;
    else high = mid;
  }
  if (low > 0) {
    const value = subtract(sorted[low - 1], subtrahend);
    if (!greatestBelow || compare(value, greatestBelow) > 0) greatestBelow = value;
  }
  if (low < sorted.length) {
    const value = subtract(sorted[low], subtrahend);
    if (compare(value, [7201n, 0n]) <= 0) throw new Error("difference in forbidden interval");
    if (!leastAbove || compare(value, leastAbove) < 0) leastAbove = value;
  }
}
// Elementary rational inequalities used in the proof. The last line
// checks 11(5/8)^20 + 9(5/8)^33 < 1/1000 after clearing denominators.
if (8n ** 11n <= 160n * 5n ** 11n) throw new Error("cluster tail bound");
if (8n ** 14n <= 144n * 5n ** 14n) throw new Error("exponent cap");
if (1000n * (11n * 5n ** 20n * 8n ** 13n + 9n * 5n ** 33n) >= 8n ** 33n)
  throw new Error("discarded and conjugate terms");
console.log(JSON.stringify({
  minExp: -32, maxExp: 43, terms: 4, groupSize: sorted.length,
  completedLowerBounds: sorted.length, emptyIntervalScaledBy1000: [7194, 7201],
  greatestPriorInThousandths: greatestBelow.map(String),
  leastSubsequentInThousandths: leastAbove.map(String),
}, null, 2));
