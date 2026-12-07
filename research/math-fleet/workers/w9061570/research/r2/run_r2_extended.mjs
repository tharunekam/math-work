import {readFileSync} from "node:fs";
import extendedPrimeSieve from "./r2_extended_sieve.mjs";
const known = JSON.parse(readFileSync(new URL("./prime-sieve.json",import.meta.url)));
const indices = known.deeper.map((p,i)=>p?null:i).filter(x=>x!==null);
const [low,high] = process.argv.slice(2).map(Number);
if (![low,high].every(Number.isSafeInteger)) throw Error("usage: node run_r2_extended.mjs LOW HIGH");
console.log(JSON.stringify(extendedPrimeSieve(low,high,indices),null,2));
