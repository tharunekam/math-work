import { terminalSquareSegment } from "./terminal_square_segment.mjs";
import { independentTerminalSquare } from "./terminal_square_independent.mjs";
import fs from "node:fs";
const receipt=JSON.parse(fs.readFileSync(new URL("./terminal-square-100m.json", import.meta.url)));
for (const expected of receipt.segments) {
  const x=terminalSquareSegment(expected.low,expected.high);
  if(JSON.stringify(x)!==JSON.stringify(expected))throw Error("segmented discriminant result differs at "+expected.low);
  const y=independentTerminalSquare(expected.low,expected.high);
  for(const k of ["admissible_prefixes","decimal_widths","ordered_size_survivors"])if(y[k]!==x[k])throw Error(k);
  const hits=x.integer_crossings.map(h=>[h.F,h.C,h.q]);
  if(JSON.stringify(hits)!==JSON.stringify(y.integer_crossings))throw Error("original quadratic result differs");
}
console.log(JSON.stringify(receipt.totals));
