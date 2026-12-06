import { readFileSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { join } from "node:path";

const width = 21;
const all = (1 << width) - 1;
const broadcast = ((1n << 462n) - 1n) / ((1n << 22n) - 1n);
const gather = ((1n << 441n) - 1n) / ((1n << 21n) - 1n);
const lowLanes = BigInt(all) * broadcast;
const highLanes = (1n << 21n) * broadcast;

function packedMatrix(rows) {
  let packed = 0n;
  for (let i = rows.length - 1; i >= 0; i--) packed = (packed << 22n) | BigInt(rows[i]);
  return packed;
}

function packedStep(matrix, frontier) {
  const hits = matrix & (BigInt(frontier) * broadcast);
  const flags = ((hits + lowLanes) & highLanes) >> 21n;
  return Number(((flags * gather) >> 420n) & BigInt(all));
}

function referenceStep(rows, frontier) {
  let result = 0;
  for (let u = 0; u < rows.length; u++)
    if (rows[u] & frontier) result |= 1 << u;
  return result;
}

function auditArchive(data) {
  const result = {distance:data.distance, originalRows:data.rows.length, layers:0, vertexComparisons:0, edges:0};
  for (const [n, edges, pivot] of data.rows) {
    if (n < 2 || n > width || pivot < 0 || pivot >= n) throw Error("invalid order or pivot");
    const rows = Array(n).fill(0);
    for (const [u,v] of edges) {
      if (u === v || u < 0 || v < 0 || u >= n || v >= n || (rows[u] & (1 << v))) throw Error("invalid graph edge");
      rows[u] |= 1 << v;
      rows[v] |= 1 << u;
    }
    const matrix = packedMatrix(rows);
    const block = all ^ (1 << pivot);
    let frontier = 1 << pivot;
    const depth = n < 16 ? 6 : 14;
    for (let k = 0; k < depth; k++) {
      const expected = referenceStep(rows, frontier);
      const actual = packedStep(matrix, frontier);
      if (actual !== expected) throw Error("neighborhood mismatch");
      frontier = actual & block;
    }
    result.layers += depth;
    result.vertexComparisons += depth*n;
    result.edges += edges.length;
  }
  return result;
}

function auditSmall() {
  let graphs = 0, frontiers = 0;
  for (let n = 1; n <= 5; n++) {
    for (let graph = 0; graph < 2 ** (n*(n-1)/2); graph++) {
      const rows = Array(n).fill(0);
      for (let v = 1; v < n; v++) for (let u = 0; u < v; u++) {
        if ((graph >> (v*(v-1)/2 + u)) & 1) {
          rows[u] |= 1 << v;
          rows[v] |= 1 << u;
        }
      }
      const packed = packedMatrix(rows);
      for (let frontier = 0; frontier < (1 << n); frontier++)
        if (packedStep(packed, frontier) !== referenceStep(rows, frontier)) throw Error("small-graph mismatch");
      graphs++;
      frontiers += 1 << n;
    }
  }
  return {graphs,frontiers};
}

const dir = process.argv[2];
if (!dir) throw Error("usage: node audit_bit_reach.mjs <worker-directory>");
const cases = [];
for (let distance = 2; distance <= 9; distance++) {
  const file = join(dir, "search", "certificates", "near-distance" + distance + ".json.gz");
  const result = auditArchive(JSON.parse(gunzipSync(readFileSync(file))));
  if (result.distance !== distance) throw Error("distance identity mismatch");
  cases.push(result);
}
console.log(JSON.stringify({small:auditSmall(),cases}, null, 2));
