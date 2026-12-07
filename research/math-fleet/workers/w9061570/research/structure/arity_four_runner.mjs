import { readFileSync } from "node:fs";
import { isDeepStrictEqual } from "node:util";
import { fourWithRepeatedTerminal, reverseFour, fourRepeatedInterior, fourSingletonInteriors, residueReplay } from "./arity_four.mjs";
const read = JSON.parse(readFileSync(new URL("./arity-checks.json", import.meta.url))).four;
function check(name, fn, args, expected) {
  const actual = fn(...args);
  if (!isDeepStrictEqual(actual,expected)) throw Error(name+" differs");
  console.log(name, JSON.stringify(actual));
}
check("power suffix",fourWithRepeatedTerminal,[],read.forward);
check("reverse power",reverseFour,[],read.reverse);
check("interior repetition",fourRepeatedInterior,[],read.interior);
for(const row of read.singleton_shards) check("singleton codes",fourSingletonInteriors,[row.qStart,row.qEnd],row);
for(const row of read.universal_shards) check("complete Hensel replay",residueReplay,[row.qStart,row.qEnd],row);
