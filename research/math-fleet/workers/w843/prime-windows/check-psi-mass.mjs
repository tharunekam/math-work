/** Replay the integral floor and two-endpoint error budgets using exact integer arithmetic. */
function root(n, k) {
  if (n < 2n) return n;
  let lo = 0n, hi = 1n << BigInt(Math.ceil(n.toString(2).length / Number(k)));
  while (hi - lo > 1n) {
    const middle = (lo + hi) >> 1n;
    if (middle ** k <= n) lo = middle;
    else hi = middle;
  }
  return hi ** k === n ? hi : lo;
}
function ceilingRoot(n, k) {
  const r = root(n, k);
  return r ** k === n ? r : r + 1n;
}
const threshold = 6n ** 16n;
const seen = new Set(), hist = {tested: 0, threshold: String(threshold), max_bits: 0,
  positive_mass_margins: 0, strict_power_margins: 0};
function check(n) {
  if (n < threshold || seen.has(n)) return;
  seen.add(n);
  const h = root(n ** 5n, 8n);
  if (h ** 8n > n ** 5n || (h + 1n) ** 8n <= n ** 5n) throw Error("incorrect floor");
  const a = ceilingRoot(n ** 9n, 16n), b = ceilingRoot((n + h) ** 9n, 16n);
  const conservativeMass = h - a - b;
  if (conservativeMass <= 0n || conservativeMass ** 16n <= n ** 9n) throw Error("mass insufficient");
  hist.tested++;
  hist.positive_mass_margins++;
  hist.strict_power_margins++;
  hist.max_bits = Math.max(hist.max_bits, n.toString(2).length);
}
for (let t = 6n; t <= 25n; t++) {
  for (const e of [-2n, -1n, 0n, 1n, 2n, t ** 7n, t ** 11n]) check(t ** 16n + e);
}
let seed = 173n;
for (let i = 0; i < 150; i++) {
  seed = (6364136223846793005n * seed + 1442695040888963407n) & ((1n << 64n) - 1n);
  check(threshold + (seed << BigInt(i % 160)));
}
console.log(JSON.stringify(hist));
