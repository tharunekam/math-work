// Run with Node.js: node verify-planar-insertion-alternatives.mjs
import {readFileSync} from "node:fs";
const records = JSON.parse(readFileSync(new URL("planar-insertion-certificates.json", import.meta.url), "utf8"));

// Each list is indexed by the insertion rank in the final 16-point order.
const alternatives = [
  {hexFree: [47, 41, 48, 42, 37, 32, 31, 35, 42, 13, 11, 9, 7, 5, 3, 0],
   cupFree: [0, 0, 0, 0, -1, 0, 0, 0, 0, -2, 1, 1, 0, -15, -19, -25]},
  {hexFree: [74, 57, 46, 34, 30, 32, 34, 36, 38, 40, 42, 44, 46, 49, 58, 72],
   cupFree: [0, -63, 26, 26, 28, 26, -11, -63, 5, -35, 0, 7, -1, -4, -7, 0]},
  {hexFree: [12, 15, 17, 19, 21, 23, 25, 52, 48, 50, 44, 50, 48, 52, 56, 62],
   cupFree: [2, -2, 0, 1, -1, 0, 0, 0, -3, -10, -17, 1, 0, 0, 0, 0]}
];

function* subsets(n, k, first = 0, prefix = []) {
  if (k === 0) {
    yield prefix;
    return;
  }
  for (let i = first; i <= n - k; i++) {
    yield* subsets(n, k - 1, i + 1, [...prefix, i]);
  }
}

const triples = [...subsets(16, 3)];
const fives = [...subsets(16, 5)];
const sixes = [...subsets(16, 6)];

function counts(heights, rank, insertedHeight) {
  // Double x only. The inserted x is the midpoint of an interior gap, or
  // one old grid step beyond an exterior endpoint. All arithmetic is integral.
  const points = heights.map((y, i) => [2 * i, y]);
  const x = rank === 0 ? -2 : rank === 15 ? 30 : 2 * rank - 1;
  points.splice(rank, 0, [x, insertedHeight]);
  const turn = (i, j, k) => {
    const [a, b] = points[i], [c, d] = points[j], [e, f] = points[k];
    return (c - a) * (f - b) - (e - a) * (d - b);
  };
  if (triples.some(t => turn(...t) === 0)) throw Error("collinear triple");
  const cups = fives.filter(([a, b, c, d, e]) =>
    turn(a, b, c) > 0 && turn(b, c, d) > 0 && turn(c, d, e) > 0).length;
  let hexagons = 0;
  for (const six of sixes) {
    const lower = [], upper = [];
    for (const v of six) {
      while (lower.length >= 2 && turn(lower.at(-2), lower.at(-1), v) < 0) lower.pop();
      while (upper.length >= 2 && turn(upper.at(-2), upper.at(-1), v) > 0) upper.pop();
      lower.push(v);
      upper.push(v);
    }
    if (lower.length + upper.length === 8) hexagons++;
  }
  return {cups, hexagons};
}

if (records.length !== 3) throw Error("wrong number of templates");
let insertions = 0, witnesses = 0;
const minima = {cupsInHexFree: Infinity, hexagonsInCupFree: Infinity};
for (const [i, row] of records.entries()) {
  const {hexFree, cupFree} = alternatives[i];
  if (row.heights.length !== 15 || hexFree.length !== 16 || cupFree.length !== 16) throw Error("dimensions");
  for (let rank = 0; rank < 16; rank++) {
    const a = counts(row.heights, rank, hexFree[rank]);
    const b = counts(row.heights, rank, cupFree[rank]);
    if (a.hexagons !== 0 || a.cups <= 0 || b.cups !== 0 || b.hexagons <= 0) throw Error("wrong alternative");
    minima.cupsInHexFree = Math.min(minima.cupsInHexFree, a.cups);
    minima.hexagonsInCupFree = Math.min(minima.hexagonsInCupFree, b.hexagons);
    insertions++;
    witnesses += 2;
  }
}
console.log(JSON.stringify({insertions, witnesses, ...minima}, null, 2));
