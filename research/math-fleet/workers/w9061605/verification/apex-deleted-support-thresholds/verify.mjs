import { readFileSync } from "node:fs";

const vertices = Array.from({ length: 14 }, (_, i) => i);
const edges = [[0,3],[0,4],[0,5],[0,8],[0,11],[1,4],[1,5],[1,6],[1,8],[1,11],[2,5],[2,6],[2,7],[2,8],[2,11],[3,6],[3,7],[3,9],[3,12],[4,7],[4,9],[4,12],[5,9],[5,12],[6,10],[6,13],[7,10],[7,13],[8,9],[8,13],[9,10],[10,11],[11,12],[12,13]];
const obstruction = [[0,3],[0,4],[0,7],[1,4],[1,5],[2,6],[2,7],[3,5],[3,6],[3,9],[4,6],[4,9],[6,8],[7,10],[8,10],[9,10]];
const grotzsch = [];
for (let i = 0; i < 5; i++) {
  grotzsch.push([i,(i+1)%5], [i+5,(i+1)%5], [i+5,(i+4)%5], [i+5,10]);
}
const contains = (mask, i) => ((mask >> i) & 1) === 1;
function check(condition, message) {
  if (!condition) throw Error(message);
}
function integer(x) {
  check(Number.isSafeInteger(x), "invalid integer");
  return BigInt(x);
}
const sum = values => values.reduce((a, b) => a + b, 0n);

function adjacency(n, pairs) {
  const rows = Array(n).fill(0);
  for (const [i, j] of pairs) {
    rows[i] |= 1 << j;
    rows[j] |= 1 << i;
  }
  return rows;
}
function bitCount(mask) {
  let count = 0;
  for (; mask; mask &= mask - 1) count++;
  return count;
}

// An image preserves the pattern's edges. Extra host edges are allowed.
function embeddingImages(pattern) {
  const patternRows = adjacency(11, pattern);
  const hostRows = adjacency(14, edges);
  const order = [];
  while (order.length < patternRows.length) {
    const remaining = patternRows.map((_, j) => j).filter(j => !order.includes(j));
    const score = j => 16 * order.filter(i => contains(patternRows[j], i)).length + bitCount(patternRows[j]);
    remaining.sort((a, b) => score(b) - score(a));
    order.push(remaining[0]);
  }
  const images = new Set();
  const map = [];
  function visit(used) {
    if (map.length === order.length) {
      images.add(used);
      return;
    }
    const v = order[map.length];
    for (const w of vertices) {
      if (contains(used, w) || bitCount(hostRows[w]) < bitCount(patternRows[v])) continue;
      if (!map.every((old, i) => !contains(patternRows[v], order[i]) || contains(hostRows[w], old))) continue;
      map.push(w);
      visit(used | (1 << w));
      map.pop();
    }
  }
  visit(0);
  return [...images];
}
function supportMasks() {
  const f = embeddingImages(obstruction), g = embeddingImages(grotzsch);
  const selected = [];
  for (let mask = 0; mask < 1 << 14; mask++) {
    // After dropping 14 and 15, meeting the four crown pairs reduces to containing 9 and 12.
    if (!(mask & 255) || !contains(mask, 9) || !contains(mask, 12)) continue;
    if (f.some(x => (x & mask) === x) && !g.some(x => (x & mask) === x)) selected.push(mask);
  }
  return selected;
}
const independent = Array.from({ length: 1 << 14 }, (_, mask) =>
  edges.every(([i, j]) => !contains(mask, i) || !contains(mask, j)));
function maximalSets(mask, labels) {
  const result = [];
  for (let s = mask; ; s = (s - 1) & mask) {
    if (independent[s] && labels.every(i => contains(s, i) || !independent[s | (1 << i)])) result.push(s);
    if (s === 0) break;
  }
  return result.sort((a, b) => a - b);
}
function verifyRow(mask, row) {
  const labels = vertices.filter(i => contains(mask, i));
  const sets = maximalSets(mask, labels);
  const [p, q] = row.threshold.map(integer);
  check(0n < p && p <= q, "threshold");
  function checkWeight(encoded, strict) {
    const weights = encoded.map(integer);
    const total = sum(weights);
    check(weights.length === labels.length && total > 0n, "weight normalization");
    check(weights.every(x => strict ? x > 0n : x >= 0n), "weight coordinates");
    const heavy = sum(weights.filter((_, i) => labels[i] < 8));
    check(strict ? 2n * heavy > total : 2n * heavy >= total, "core inequality");
    for (const s of sets) {
      const mass = sum(weights.filter((_, i) => contains(s, labels[i])));
      check(q * mass <= p * total, "independent-set mass");
    }
  }
  checkWeight(row.weights, false);
  const dual = row.dual;
  const scale = integer(dual.den), core = integer(dual.core), offset = integer(dual.offset);
  const terms = dual.sets.map(([mask, y]) => [mask, integer(y)]);
  check(terms.every(([s, y]) => sets.includes(s) && y >= 0n), "invalid dual set");
  check(scale > 0n && core >= 0n && sum(terms.map(t => t[1])) === scale, "dual normalization");
  check((2n * offset + core) * q === 2n * scale * p, "primal-dual equality");
  for (const i of labels) {
    const mass = sum(terms.filter(([s]) => contains(s, i)).map(t => t[1]));
    check(mass >= offset + (i < 8 ? core : 0n), "lower-bound coordinate");
  }
  if (row.endpoint.kind === "attained") {
    checkWeight(row.endpoint.weights, true);
    return;
  }
  check(row.endpoint.kind === "limit", "endpoint tag");
  const n = labels.length;
  const forms = labels.map(i => labels.map(j => BigInt(i === j)));
  forms.push(labels.map(i => i < 8 ? 1n : -1n));
  for (const s of sets) forms.push(labels.map(i => p - q * BigInt(contains(s, i))));
  const multipliers = row.endpoint.multipliers.map(([i, y]) => [i, integer(y)]);
  check(multipliers.every(([i, y]) => Number.isInteger(i) && i >= 0 && i < forms.length && y >= 0n), "invalid multiplier");
  check(sum(multipliers.filter(([i]) => i <= n).map(t => t[1])) > 0n, "missing strict inequality");
  for (let j = 0; j < n; j++) {
    check(sum(multipliers.map(([i, y]) => y * forms[i][j])) === 0n, "endpoint identity");
  }
}
function verify(packet) {
  const expected = supportMasks();
  const actual = Object.keys(packet).map(Number).sort((a, b) => a - b);
  check(expected.length === 53 && expected.length === actual.length && expected.every((x, i) => x === actual[i]), "support census");
  const totals = {};
  for (const mask of expected) {
    const row = packet[mask];
    verifyRow(mask, row);
    const key = row.threshold.join("/") + " " + row.endpoint.kind;
    totals[key] = (totals[key] ?? 0) + 1;
  }
  return totals;
}

const packet = JSON.parse(readFileSync(new URL("./thresholds.json", import.meta.url), "utf8"));
console.log(JSON.stringify(verify(packet), null, 2));
