import { readFile } from "node:fs/promises";
import assert from "node:assert/strict";
import { evenPowerfulTail } from "./even-powerful.mjs";
import { evenHigherTerminal } from "./higher-terminal.mjs";
const expected=JSON.parse(await readFile(new URL("./even-powerful-receipt.json",import.meta.url),"utf8"));
assert.deepEqual(evenHigherTerminal(),expected.higher_terminal);
assert(2**2!==22);
const only=process.argv[2]===undefined?null:Number(process.argv[2]);
const selected=expected.leading_exponent_rows.filter(row=>only===null||row.firstExponent===only);
assert(selected.length>0);
for(const row of selected){
  const got=evenPowerfulTail(row.firstExponent);
  assert.deepEqual(got,row);
  assert.equal(got.fixed.length,0);
  console.log(JSON.stringify({leading_exponent:row.firstExponent,result:"verified",large_prefixes:got.large_prefixes}));
}
