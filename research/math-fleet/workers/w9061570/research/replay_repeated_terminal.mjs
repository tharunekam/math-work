import fs from "node:fs";
import { repeatedTerminalSegment } from "./repeated_terminal_segment.mjs";
import { repeatedTerminalCongruence } from "./repeated_terminal_congruence.mjs";
const r=JSON.parse(fs.readFileSync(new URL("./repeated-terminal-100m.json", import.meta.url)));
for(const row of r.primary) {
  if(JSON.stringify(repeatedTerminalSegment(row.low,row.high))!==JSON.stringify(row))throw Error("crossing check differs at "+row.low);
}
let cursor=0;
repeatedTerminalCongruence(100000000,500000,row=>{
  if(JSON.stringify(row)!==JSON.stringify(r.independent[cursor++]))throw Error("congruence check differs at "+row.low);
});
if(cursor!==200)throw Error("incomplete congruence replay");
console.log(JSON.stringify(r.totals));
