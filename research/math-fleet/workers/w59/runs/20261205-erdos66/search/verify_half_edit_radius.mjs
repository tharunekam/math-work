import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";

// Exact ordered-pair filters for zero, one, or two Boolean edits outside a rounding face.
function verifyEditRadius(full, halves, first, limit) {
  const flag = Array.from({length: limit + 1}, (_, i) => 1n << BigInt(i));
  const all = (flag[limit] << 1n) - 1n;
  const free = halves.reduce((mask, i) => mask ^ flag[i], all);
  const lo = new Int16Array(limit), hi = new Int16Array(limit);
  for (let n = first; n < limit; ++n) {
    const k = 31 - Math.clz32(n + 1);
    const slack = 1 + Math.floor(Math.sqrt(k - 1));
    lo[n] = 2 * (k - slack);
    hi[n] = 2 * (k + slack);
  }
  const report = {roundings: 0, best_rounding_violations: limit, best_masks: [],
    checked_after_original_rows: 0, solutions: []};
  for (let mask = 0; mask < 2 ** halves.length; ++mask) {
    const selected = full.concat(halves.filter((_, j) => (mask >> j) & 1));
    const occupied = new Uint8Array(limit + 1);
    const rows = new Uint16Array(limit);
    for (const a of selected) occupied[a] = 1;
    for (const a of selected)
      for (const b of selected)
        if (a + b < limit) rows[a + b]++;
    const bad = [];
    for (let n = first; n < limit; ++n)
      if (rows[n] < lo[n] || rows[n] > hi[n]) bad.push(n);
    if (bad.length <= report.best_rounding_violations) {
      if (bad.length < report.best_rounding_violations) report.best_masks = [];
      report.best_rounding_violations = bad.length;
      report.best_masks.push(mask);
    }
    report.roundings++;
    if (!bad.length) report.solutions.push([mask]);
    // A sentinel at 'limit' accounts for a missing second toggle.
    const delta = (x, n) => x > n ? 0 :
      2 * (1 - 2 * occupied[x]) * occupied[n - x] + Number(2 * x === n);
    const admissible = (n, v) => lo[n] <= v && v <= hi[n];
    const filters = bad.map(n => {
      const bits = [0n, 0n, 0n, 0n, 0n];
      for (const partner of selected) {
        const y = n - partner;
        if (y >= 0) bits[delta(y, n) + 2] |= flag[y];
      }
      if (n % 2 === 0) bits[delta(n / 2, n) + 2] |= flag[n / 2];
      bits[2] = all ^ (bits[0] | bits[1] | bits[3] | bits[4]);
      const allowed = [];
      for (let dx = -2; dx <= 2; ++dx) {
        let eligible = 0n;
        for (let dy = -2; dy <= 2; ++dy)
          if (admissible(n, rows[n] + dx + dy)) eligible |= bits[dy + 2];
        allowed.push(eligible);
      }
      return {n, allowed};
    });
    for (let x = 0; x < limit; ++x) {
      if (!(free & flag[x])) continue;
      let remaining = free & -(flag[x] << 1n);
      const sx = 1 - 2 * occupied[x];
      for (const {n, allowed} of filters) {
        const dx = delta(x, n);
        let options = allowed[dx + 2];
        const y = n - x;
        // Both toggles occur in the same ordered pair only at their sum.
        if (y > x) {
          const corrected = rows[n] + dx + delta(y, n) + 2 * sx * (1 - 2 * occupied[y]);
          options = admissible(n, corrected) ? options | flag[y] : options & ~flag[y];
        }
        remaining &= options;
        if (!remaining) break;
      }
      while (remaining) {
        const lowest = remaining & -remaining;
        remaining ^= lowest;
        const y = lowest.toString(2).length - 1;
        report.checked_after_original_rows++;
        const sy = y === limit ? 0 : 1 - 2 * occupied[y];
        let good = true;
        for (let n = first; n < limit && good; ++n)
          good = admissible(n, rows[n] + delta(x, n) + delta(y, n) +
            (n === x + y ? 2 * sx * sy : 0));
        if (good) report.solutions.push(y === limit ? [mask, x] : [mask, x, y]);
      }
    }
  }
  return report;
}

const [donorPath, pointPath] = process.argv.slice(2);
if (!donorPath || !pointPath) throw Error("expected the donor and half-integral JSON paths");
const raw = readFileSync(donorPath);
const donor = JSON.parse(raw);
const point = JSON.parse(readFileSync(pointPath));
if (createHash("sha256").update(raw).digest("hex") !== point.reference_sha256 ||
    point.reference_sha256 !== "db3db915742f778658770dbd13527932908fa90de2734c62a1fb78c179a7f447" ||
    donor.target !== "e66-log2-v1" || donor.horizon !== 4382 ||
    point.first_row !== 64 || point.horizon !== 4383 || point.denominator !== 2)
  throw Error("wrong donor or finite problem");
function coordinates(values) {
  if (!Array.isArray(values) || values.some((x, i) => !Number.isInteger(x) ||
      x < 0 || x >= point.horizon || (i > 0 && values[i - 1] >= x)))
    throw Error("coordinates must be distinct, ordered and inside the horizon");
  return values;
}
const full = new Set(coordinates(donor.elements));
for (const n of coordinates(point.remove_full)) if (!full.delete(n)) throw Error("invalid deletion");
for (const n of coordinates(point.add_full)) {
  if (full.has(n)) throw Error("invalid insertion");
  full.add(n);
}
const halves = coordinates(point.half);
if (halves.length !== 9 || halves.some(n => full.has(n))) throw Error("invalid half coordinates");
console.log(JSON.stringify(verifyEditRadius([...full], halves, 64, 4383), null, 2));
