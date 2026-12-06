import {readFileSync} from "node:fs";
import {deeperPlan} from "./plan-seven.mjs";

const witness = JSON.parse(readFileSync(new URL("./witness139.json", import.meta.url)));
const previous = JSON.parse(readFileSync(new URL("./alignment-seven.json", import.meta.url)));
const preferred = previous.representatives.flatMap(label =>
  Array.from({length:11}, (_, r) => label + "-" + r));
const plan = deeperPlan(witness.cutoff, witness.length + 1, witness.primes, [2,3,5,7,11], preferred);
process.stdout.write(JSON.stringify(plan, null, 2) + "\n");
