import fs from "node:fs";
import crypto from "node:crypto";
import zlib from "node:zlib";
import { fourCornerSearch } from "./signed_four_corner_coordinates.mjs";
import { nearbyEdges, perimeterCases } from "./oriented_perimeter_search.mjs";

const [tablePath, receiptPath, capText] = process.argv.slice(2);
const table = JSON.parse(fs.readFileSync(tablePath, "utf8"));
const receipt = JSON.parse(fs.readFileSync(receiptPath, "utf8"));
const cap = Number(capText ?? 900000);
if (!Number.isInteger(cap) || cap <= 0) throw Error("expected positive node budget per ordering");
function decode(entry) {
  const bytes = zlib.gunzipSync(Buffer.from(entry.base64_gzip, "base64"));
  if (bytes.length !== 16 * entry.count ||
      crypto.createHash("sha256").update(bytes).digest("hex") !== entry.sha256) throw Error("invalid boundary table");
  return Array.from({ length: entry.count }, (_, i) => [bytes.readUInt32LE(16*i), bytes.readUInt32LE(16*i + 8)]);
}
const h = decode(table.horizontal), v = decode(table.vertical);
const candidates = nearbyEdges(h, v, receipt.seedBoundary, receipt.maximumDistance)
  .filter(q => q.total >= (receipt.minimumDistance ?? 0));
const known = new Map(receipt.cases.map(c => [c.edges.join(","), c]));
if (known.size !== candidates.length) throw Error("different geometric candidate count");
const sum = { quartets: 0, orderings: 0, overlap: 0, exhausted: 0, nodes: 0 };
for (const q of candidates) {
  const expected = known.get(q.ids.join(","));
  if (!expected || expected.distance !== q.total) throw Error("different candidate");
  const [b,t,l,r] = q.ids;
  const result = perimeterCases(table.side, table.labels, [h[b],h[t],v[l],v[r]], fourCornerSearch, {seed:1,cap});
  if (result.witness) throw Error("found exact geometric witness: " + JSON.stringify(result.witness));
  if (result.stats.limited) throw Error("unresolved orderings at requested cap: " + JSON.stringify(q));
  const stats = result.stats;
  if (stats.tuples !== expected.orderings || stats.overlap !== expected.overlap || stats.closed !== expected.exhausted) throw Error("different number of exhausted orderings");
  sum.quartets++; sum.orderings+=stats.tuples; sum.overlap+=stats.overlap; sum.exhausted+=stats.closed; sum.nodes+=stats.nodes;
}
console.log(JSON.stringify(sum));
