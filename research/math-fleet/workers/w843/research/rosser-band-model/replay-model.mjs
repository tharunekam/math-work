import {readFileSync} from "node:fs";
import {checkedHorner25} from "./verify-horner-25.mjs";
import {verify} from "./ordered-fixtures.mjs";
import {compareTransfers} from "./transfer-fixtures.mjs";
import {backwards} from "./backward-recurrence.mjs";
import {horner} from "./backward-horner.mjs";
import {intervalHorner} from "./interval-horner.mjs";

const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url)));
function match(n,actual,expected=read(n)){
  if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error("independent replay differs: "+n);
  console.log("replayed",n);
}
match("ordered-fixtures.json",verify());
match("transfer-fixtures.json",compareTransfers());
match("backward-96.json",backwards());
match("horner-96.json",horner());
const low=horner(1229,511,3,25);
match("horner-25.json",low);
if(BigInt(low.mixed_numerator)<=(1n<<25n))throw Error("the exact mixed margin is insufficient");
const coarse=read("coarse-costs.json");
for(const row of coarse.grid_36bit)match("width "+row.width,intervalHorner(row.width,row.bits),row);
for(const row of coarse.width_two)match("precision "+row.bits,intervalHorner(row.width,row.bits),row);
for(const row of coarse.exact_costs_8_to_24_bits){
  const r=horner(1229,511,3,row.bits);
  if(r.lower!==row.lower||r.upper!==row.upper||r.mixed_numerator!==row.mixed_numerator)throw Error("precision sweep differs");
}

const independent=checkedHorner25();
match("independent-horner-25.json",independent);
for(const key of ["lower","upper","mixed_numerator","checkpoints"]){
  if(JSON.stringify(independent[key])!==JSON.stringify(low[key]))throw Error("second 25-bit evaluator differs at "+key);
}
