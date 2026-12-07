import {readFileSync, writeFileSync} from "node:fs";
import {allRectangles, knownSquares, matchComponents} from "../../order14/rect-closure/rectangle_atlas.mjs";
import {rectangleClosure} from "../../strip-squares/low52/conditioned_rectangle_closure.mjs";

const read = path => JSON.parse(readFileSync(new URL(path, import.meta.url), "utf8"));
const latest = read("through52-prefixes.json");
const two = read("../low52-two-singles-and-order25.json");
const first = read("../low52-completions.json");
const inventory = new Map(knownSquares().map(row => [row[2], row]));
function addSquare(mask) {
  if (inventory.has(mask)) return;
  let remaining = BigInt("0x" + mask), area = 0;
  while (remaining) {
    const bit = remaining & -remaining, k = bit.toString(2).length;
    area += k * (k + 1);
    remaining ^= bit;
  }
  const side = Math.sqrt(area);
  if (!Number.isInteger(side)) throw Error("Non-square source " + mask);
  inventory.set(mask, [side, side, mask, "square"]);
}
for (const row of [...first.new_certificates, ...two.new_certificates]) addSquare(row.mask);
for (const [mask] of read("coverage.json").genuine) addSquare(mask);
for (const row of latest.newSubstitutions) addSquare(row.mask);
if (inventory.size !== latest.union) throw Error("Incomplete source corpus");
const rectangles = allRectangles();
const sources = [...rectangles, ...inventory.values()];
const cases = [...new Map(latest.one_square_tails.map(t => [t.side + "," + t.remaining, t])).values()];
if (cases.length !== 598) throw Error("Unexpected target inventory");
const groups = matchComponents(cases, sources);
const results = [];
for (const [i, target] of cases.entries()) {
  const components = groups[i].map(id => [...sources[id].slice(0, 3), id]);
  const answer = rectangleClosure(components, target.side, target.remaining);
  const row = {target, inputs: components.length, status: answer.status, states: answer.states,
               edgeTests: answer.joins, windmillTests: answer.windPairs, rounds: answer.rounds};
  if (answer.status === "found") {
    row.construction = answer.construction;
    row.sourceRows = answer.construction.filter(([, node]) => node.kind === "source")
      .map(([, node]) => [node.parts, sources[node.parts]]);
  }
  results.push(row);
}
const summary = {
  physicalRectangleInventories: rectangles.length, physicalSquareInventories: inventory.size,
  targets: cases.length, references: groups.reduce((sum, g) => sum + g.length, 0),
  sourcesUsed: new Set(groups.flat()).size, states: results.reduce((sum, row) => sum + row.states, 0),
  found: results.filter(row => row.status === "found").length,
  limited: results.filter(row => row.status === "limited").length
};
console.log(JSON.stringify(summary));
const output = process.argv[2];
if (output) writeFileSync(output, JSON.stringify({summary, results}) + "\n");
