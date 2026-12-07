import assert from "node:assert/strict";
import fs from "node:fs";
import {checkLargestPrime} from "./largest_prime.mjs";
const saved=JSON.parse(fs.readFileSync(new URL("./largest-prime-53.json",import.meta.url)));
const old=JSON.parse(fs.readFileSync(new URL("../terminal-smooth-47-stream.json",import.meta.url)));
const ctl=checkLargestPrime(47,1,5);
assert.deepEqual(ctl,saved.comparison_47);
const prior=old.rows.find(x=>x.e===1);
assert.deepEqual([ctl.prefixes,ctl.suffixes,ctl.whole],[prior.prefixes,prior.suffixes,prior.whole_residues]);
for(const row of saved.rows){
 const e=row.first.e,cut=e<9?5:4;
 assert.deepEqual(checkLargestPrime(53,e,cut),row.first);
 assert.deepEqual(checkLargestPrime(53,e,cut,"digit"),row.second);
 assert.deepEqual(row.first.hits||[],[]);
}
console.log("All exponent rows through 15 verified; zero fixed points.");
