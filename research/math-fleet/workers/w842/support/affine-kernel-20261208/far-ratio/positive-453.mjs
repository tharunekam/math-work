// Select occupied labels first, then choose a positive number of slots on each.
// This positive expansion independently audits the 453m profile, with no
// differentiated-polynomial recurrence. Based on W842's 476m endpoint audit.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";

const E = 74;
const period = 16;
const tri = n => n * (n - 1) / 2;

function minimumOrder(s) {
  const limit = 453 * (tri(s - 2) + 3);
  let low = 0;
  let high = 20 * s;
  while (low + 1 < high) {
    const mid = Math.floor((low + high) / 2);
    if (tri(4 * mid - 1) + 2 < limit) low = mid;
    else high = mid;
  }
  assert.ok(tri(4 * low - 1) + 2 < limit && limit <= tri(4 * high - 1) + 2);
  return low;
}

function powers(base, degree) {
  const values = [1n];
  for (let i = 1; i <= degree; i++) values.push(values[i - 1] * base);
  return values;
}

function binomialRow(n, degree) {
  const row = [1n];
  for (let j = 1; j <= degree; j++) {
    row.push(row[j - 1] * BigInt(n + 1 - j) / BigInt(j));
  }
  return row;
}

function population(r, d, labels, P, Q) {
  const table = Array.from({ length: r + 1 }, () => Array(period).fill(0n));
  const stop = Math.min(r, labels);
  const labelChoices = binomialRow(labels, stop);
  const slotChoices = binomialRow(d, d);
  const pPowers = powers(P, stop), qPowers = powers(Q, r);
  let counts = Array(r + 1).fill(0n);
  counts[0] = 1n;
  for (let u = 0; u <= stop; u++) {
    const maxTaken = Math.min(r, d * u);
    const chosen = labelChoices[u] * pPowers[u];
    for (let n = u; n <= maxTaken; n++) {
      table[n][u % period] += counts[n] * chosen * qPowers[n - u];
    }
    if (u === stop) break;
    const next = Array(r + 1).fill(0n);
    for (let n = u; n <= maxTaken; n++) {
      for (let j = 1; j <= Math.min(d, r - n); j++) {
        next[n + j] += counts[n] * slotChoices[j];
      }
    }
    counts = next;
  }
  return table;
}

function addProduct(out, xs, ys) {
  for (let i = 0; i < period; i++) {
    for (let j = 0; j < period; j++) out[(i + j) % period] += xs[i] * ys[j];
  }
}

function audit(s) {
  const q = minimumOrder(s), r = Math.ceil(s / 2), M = 6 * q + E;
  let P = BigInt(95 * 15625 * s), Q = BigInt(100 * 102024 * (4 * q - s));
  let a = P, b = Q;
  while (b !== 0n) [a, b] = [b, a % b];
  P /= a;
  Q /= a;
  assert.ok(P > 0n && P < Q && q > E + r && 3 * q > 10 * E + 9 * r);
  const six = population(r, 6, q - E, P, Q);
  const seven = population(r, 7, E, P, Q);
  const role = Array(period).fill(0n);
  for (let n = 0; n <= r; n++) addProduct(role, six[n], seven[r - n]);
  let factorial = 1n;
  let falling = 1n;
  for (let n = 0; n < r; n++) {
    factorial *= BigInt(n + 1);
    falling *= BigInt(M - n);
  }
  for (let j = 0; j < period; j++) role[j] *= factorial;
  const two = Array(period).fill(0n), four = Array(period).fill(0n);
  addProduct(two, role, role);
  addProduct(four, two, two);
  let weighted = 0n;
  for (let j = 0; j < period; j++) {
    const delta = (s - j) % period;
    weighted += four[j] * P ** BigInt(delta) * Q ** BigInt(period - 1 - delta);
  }
  const denseDen = Q ** BigInt(period - 1) * factorial * falling ** 3n
    * P ** BigInt(s) * Q ** BigInt(4 * r - s);
  const pairNum = 2n * BigInt(30 * q + 12 * E) ** 2n;
  const pairDen = BigInt(M) * BigInt(M - 1);
  const denominator = denseDen * pairDen;
  const slack = BigInt(E + 2) * denominator - weighted * pairDen - pairNum * denseDen;
  assert.ok(slack > 0n);
  return {q, role, margin: Number(1000000n * slack / denominator)};
}

const rows = [], digest = createHash("sha256");
for (let s = 86; s <= 362; s++) {
  const {q, role, margin} = audit(s);
  rows.push([s, q, margin]);
  digest.update(`${s},${q},${role.join(",")}\n`);
}
const result = {
  orders: rows.length,
  residueVectorSha256: digest.digest("hex"),
  rowsSha256: createHash("sha256").update(JSON.stringify(rows)).digest("hex")
};
assert.equal(result.residueVectorSha256, "65f78198ce9e047ba591990fcaec040b38ad9abba18f1ea97ab419a60ea081b3");
assert.equal(result.rowsSha256, "e4d8368b5589dfe9d332aa7a8f64d371527bebc2bcbe6a634e4a5600cfc54932");
console.log(JSON.stringify(result, null, 2));
