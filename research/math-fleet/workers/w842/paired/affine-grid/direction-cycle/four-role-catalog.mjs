import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {pathToFileURL} from "node:url";
import * as bin from "../../girth-six/model.mjs";
import * as affine from "../refined-sweep/model.mjs";
import {homogeneousTwo} from "../refined-246/verify246.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";
import {partialSafe} from "./higher-tail.mjs";

const models = {g: bin, f: affine};
export const profiles = [
  [2002, 3, "f"],
  [2003, 4, "f"],
  [2135, 5, "f"],
  [2264, 3, "f"],
  [2265, 4, "f"],
  [2266, 5, "f"],
  [2395, 3, "f"],
  [2396, 4, "f"],
  [2397, 5, "f"],
  [2534, 3, "f"],
  [2535, 4, "f"],
  [2536, 5, "f"],
  [2679, 3, "f"],
  [2680, 4, "f"],
  [2681, 5, "f"],
  [2824, 3, "f"],
  [2825, 4, "f"],
  [2826, 5, "f"],
  [2969, 3, "f"],
  [2970, 4, "f"],
  [2971, 5, "f"],
  [3128, 3, "f"],
  [3129, 4, "f"],
  [3130, 5, "f"],
  [3287, 3, "f"],
  [3288, 4, "f"],
  [3289, 5, "f"],
  [3446, 3, "f"],
  [3447, 4, "f"],
  [3448, 5, "f"],
  [3605, 3, "f"],
  [3606, 4, "f"],
  [3607, 5, "f"],
  [3780, 3, "f"],
  [3781, 4, "f"],
  [3782, 5, "f"],
  [3955, 3, "f"],
  [3956, 4, "f"],
  [3957, 5, "f"],
  [4130, 3, "f"],
  [4131, 4, "f"],
  [4132, 5, "f"],
  [4307, 5, "f"],
  [4308, 4, "g"],
  [4309, 5, "g"],
  [4496, 3, "f"],
  [4497, 4, "f"],
  [4498, 5, "f"],
  [4687, 3, "f"],
  [4688, 4, "f"],
  [4689, 5, "f"],
  [4878, 3, "f"],
  [4879, 4, "f"],
  [4880, 5, "f"],
  [5071, 5, "f"],
  [5072, 4, "g"],
  [5073, 5, "g"],
  [5276, 3, "f"],
  [5277, 4, "f"],
  [5278, 5, "f"],
  [5483, 3, "f"],
  [5484, 4, "f"],
  [5485, 5, "f"],
  [5690, 3, "f"],
  [5691, 4, "f"],
  [5692, 5, "f"],
  [5899, 5, "f"],
  [5900, 4, "g"],
  [5901, 5, "g"],
  [6120, 3, "f"],
  [6121, 4, "f"],
  [6122, 5, "f"],
  [6343, 3, "f"],
  [6344, 4, "f"],
  [6345, 5, "f"],
  [6566, 3, "f"],
  [6567, 4, "f"],
  [6568, 5, "f"],
];

// These seven singleton certificates complete the two-class search.
const markers = [
  [2534, 3790, 39, 97, 1, 3928],
  [2824, 3790, 22, 172, 1, 1741],
  [4308, 8583, 38, 126, 1, 1022],
  [4308, 8812, 74, 119, 1, 1741],
  [4309, 9106, 20, 134, 1, 1022],
  [5073, 7797, 49, 159, 1, 1741],
  [5900, 8798, 6, 133, 1, 2480],
];

const digest = value => createHash("sha256").update(JSON.stringify(value)).digest("hex");

export function verifyFourRoleCatalog() {
  const results = [];
  for (const [target, h, model] of profiles) {
    const internal = target - h;
    assert.ok(partialSafe(target, h));
    assert.ok(models[model].internalGaps.includes(internal));
    const required = models[model].finiteMissing.filter(k => k > internal).map(k => k + h);
    const {rows, remaining} = homogeneousTwo(target, required, 192);
    const extras = markers.filter(row => row[0] === target);
    assert.deepEqual(remaining, extras.map(row => row[1]));
    rows.push(...extras);
    rows.sort((a, b) => a[1] - b[1]);
    assert.deepEqual(rows.map(row => row[1]), required);

    let edges = 0;
    let patterns = 0;
    let maxAnchors = 0;
    for (const [m, total, a, b, d, code] of rows) {
      const graph = verifyGraph([m], total, a, b, d, code);
      edges += graph.edges;
      patterns += graph.patterns;
      maxAnchors = Math.max(maxAnchors, graph.order);
    }
    results.push({target, h, internal, model, graphs: rows.length, edges, patterns,
      maxAnchors, rowsSha256: digest(rows)});
  }
  const resultSha256 = digest(results);
  assert.equal(resultSha256, "7ef52ea41a71bdd09f45fed2d9efade3f9a4eacd027b0b49de1f1412c8bd46e9");
  return {targets: results.length, graphs: results.reduce((sum, x) => sum + x.graphs, 0),
    edges: results.reduce((sum, x) => sum + x.edges, 0),
    patterns: results.reduce((sum, x) => sum + x.patterns, 0), resultSha256, results};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifyFourRoleCatalog(), null, 2));
}
