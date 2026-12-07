// Generate one reproducible contact-and-scale witness per distinct subinventory.
// Run in this directory with node rectangular-donors-from-squares.mjs [parent bound].
import {readFileSync} from "node:fs";
import {allLifts} from "./signed_squared_square_lifts.mjs";
const limit=Number(process.argv[2]??126);
const perfect=readFileSync(new URL("./perfect-square-seeds-21-24.jsonl",import.meta.url),"utf8").trim().split(/\r?\n/).map(JSON.parse);
const imperfect=JSON.parse(readFileSync(new URL("./imperfect-squared-layouts-13-20.json",import.meta.url),"utf8")).seeds.map(({side,squares})=>[side,squares.map(([s,x,y])=>[s,x,y,s,s])]);
const seen=new Set();
for (const [seed,[side,tiles]] of [...perfect,...imperfect].entries()) {
  const lifts=allLifts(side,tiles,limit,1);
  if (!lifts.out) {
    console.error(JSON.stringify({seed,status:lifts.status}));
    continue;
  }
  for (const [mask,[parent,placement,signsAndScale]] of lifts.out) {
    const key=parent+":"+mask;
    if(seen.has(key))continue;
    seen.add(key);
    console.log(JSON.stringify({parent,mask,seed,signsAndScale,placement}));
  }
}
