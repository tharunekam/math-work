// Run with Node and redirect stdout into a dissection recipe stream.
// node wider_rectangular_lifts.mjs 1 126 > rectangles.ndjson
import {readFileSync} from "node:fs";
import {allLifts} from "./signed_squared_square_lifts.mjs";
const load = name => readFileSync(new URL(name,import.meta.url),"utf8");
const gap=Number(process.argv[2]), cap=Number(process.argv[3] ?? 126);
if (![1,2].includes(gap) || !Number.isSafeInteger(cap) || cap<1)
  throw new Error("usage: node wider_rectangular_lifts.mjs HEIGHT_MINUS_WIDTH LABEL_CAP");
const perfect=load("./perfect-square-seeds-21-24.jsonl").trim().split(/\r?\n/).map(JSON.parse);
const imperfect=JSON.parse(load("./imperfect-squared-layouts-13-20.json")).seeds.map(({side,squares}) =>
  [side,squares.map(([s,x,y])=>[s,x,y,s,s])]);
const seen=new Set();
const stats={gap,cap,seeds:0,rigid:0,underdetermined:0,integralCandidates:0,placements:0};
for (const [i,[width,tiles]] of [...perfect,...imperfect].entries()) {
  ++stats.seeds;
  const result=allLifts(width,tiles,cap,gap,undefined,Infinity);
  if (!result.out) {
    ++stats.underdetermined;
    continue;
  }
  ++stats.rigid;
  stats.integralCandidates+=result.checked;
  stats.placements+=result.valid;
  for (const [hex,[side,,certificate]] of result.out) {
    const key=side+":"+hex;
    if (seen.has(key)) continue;
    seen.add(key);
    console.log(JSON.stringify([side,hex,i,...certificate]));
  }
}
console.error(JSON.stringify({...stats,distinct:seen.size}));
