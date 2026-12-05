// Run with Node 18+ and the pinned worker's r121/finite-square-inventory-masks.json.
import { readFileSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { createHash } from "node:crypto";

const maxLabel = 96;
const maxResidual = 30;
const catalogue = JSON.parse(readFileSync(process.argv[2], "utf8"));
const compressed = Buffer.from(catalogue.gzip_base64, "base64");
if (createHash("sha256").update(compressed).digest("hex") !== catalogue.compressed_sha256)
  throw new Error("Atlas checksum mismatch");
const inventories = new Set();
let mask = 0n, delta = 0n, shift = 0n;
for (const byte of gunzipSync(compressed)) {
  delta |= BigInt(byte & 127) << shift;
  if (byte & 128) {
    shift += 7n;
    continue;
  }
  mask += delta;
  inventories.add(mask.toString(16));
  delta = shift = 0n;
}
if (inventories.size !== 40299 || shift !== 0n) throw new Error("Bad atlas length");
const extraInventories = ["4b000db08d78f","201330f5bdff7","5007803b3fe5e","64e24025fdfb","49418072c1deb","4d930027f2a2","4d930027d5f6","16d803ae852d","500b60197abf6","26d8035e852d","4941807491ef2","20db10007b8fd","106c904f58459","16d8038cfdc3","4a1180b469965","1064906f5fd7f","4d930017b7be","106c9056d8455","4a1180b459aa5","106c900f9cffb","4a2180b169967","4a1180b1ac379","106c903ad8457","106c9056d882d","106c905698dfd","4a2180b239aa5","4d93001baf7f","106c9016ddbef","106c90567833e","106c903ad882f","4a2180b265963","106c903a98dff","4a2180b255aa3","4a2180b2658de","106c905658fb7","4f36b5ffddeba","4f36b5ffddde7","7e23e7f681ff6","c000ff0ff","c30ff0cf3f","330cc30c33fc","ccf0f03c3c","c03c3ccf03c","3fffc0c0cc","4b0005b1afaf7","39a110935ff3","48583030db0bf","485830315a87f","485830303ebfb","4858303152edf","485820327feff","74db37e75dfbf","7b4b99e3dffed"];
for (const value of extraInventories) inventories.add(value);

function decode(hex) {
  const mask = BigInt("0x" + hex);
  let count = 0, area = 0, minimum = 0, maximum = 0;
  for (let i = 1; i <= maxLabel; ++i) {
    if (!(mask & (1n << BigInt(i - 1)))) continue;
    count++;
    area += i * (i + 1);
    if (!minimum) minimum = i;
    maximum = i;
  }
  const side = Math.sqrt(area);
  if (!Number.isInteger(side)) throw new Error("Non-square inventory " + hex);
  return { hex, mask, count, side, area, minimum, maximum };
}
const boards = [...inventories].map(decode).sort((a, b) => a.minimum - b.minimum || a.maximum - b.maximum);
const words = [0, 1, 2].map(i => Int32Array.from(boards, b => Number((b.mask >> BigInt(32 * i)) & 0xffffffffn)));
function disjoint(i, j) {
  return !(words[0][i] & words[0][j]) && !(words[1][i] & words[1][j]) && !(words[2][i] & words[2][j]);
}
const forward = boards.map(() => []);
const cliqueCounts = Array(8).fill(0), prefixCovers = [], candidates = boards.length ? Array.from({length:8}, () => []) : [];
for (let i = 0; i < boards.length; ++i) {
  for (let j = i + 1; j < boards.length; ++j) {
    if (!disjoint(i, j)) continue;
    forward[i].push(j);
    cliqueCounts[2]++;
    if (boards[i].count + boards[j].count === Math.max(boards[i].maximum, boards[j].maximum))
      prefixCovers.push([boards[i].hex, boards[j].hex]);
  }
}
const seenResiduals = new Set();
function extend(path, compatible, area, count, maximum) {
  for (let p = 0; p < compatible.length; ++p) {
    const id = compatible[p], board = boards[id], chosen = [...path, id];
    const newArea = area + board.area, newCount = count + board.count;
    const newMaximum = Math.max(maximum, board.maximum), t = chosen.length;
    cliqueCounts[t]++;
    if (newCount === newMaximum) prefixCovers.push(chosen.map(i => boards[i].hex));
    for (let n = newMaximum; n <= Math.min(maxLabel, newCount + maxResidual); ++n) {
      const residualArea = n * (n + 1) * (n + 2) / 3 - newArea;
      if (residualArea < 16 * 16) continue;
      const side = Math.sqrt(residualArea);
      if (!Number.isInteger(side) || side % 2) continue;
      let residual = (1n << BigInt(n)) - 1n;
      for (const i of chosen) residual ^= boards[i].mask;
      if (residual.toString(2).length >= side) continue;
      const key = [n, t, residual.toString(16)].join("/");
      if (seenResiduals.has(key)) continue;
      seenResiduals.add(key);
      candidates[t].push([n, n - newCount, side, residual.toString(16),
        ...chosen.flatMap(i => [boards[i].side, boards[i].hex])]);
    }
    const next = [];
    for (let r = p + 1; r < compatible.length; ++r)
      if (disjoint(id, compatible[r])) next.push(compatible[r]);
    if (next.length) extend(chosen, next, newArea, newCount, newMaximum);
  }
}
const stamp = new Int32Array(boards.length);
for (let i = 0; i < boards.length; ++i) {
  for (const id of forward[i]) stamp[id] = i + 1;
  for (const j of forward[i]) {
    const next = forward[j].filter(k => stamp[k] === i + 1);
    if (next.length) extend([i, j], next, boards[i].area + boards[j].area,
      boards[i].count + boards[j].count, Math.max(boards[i].maximum, boards[j].maximum));
  }
}
for (const group of candidates) group.sort((a, b) => a[1] - b[1] || a[0] - b[0]);
console.log(JSON.stringify({ vertexCount: boards.length, cliqueCounts, prefixCovers, candidates }));
