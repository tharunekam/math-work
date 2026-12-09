"use strict";
const fs = require("fs");
const path = require("path");
const {searchPrefixExtension} = require("./search-least-next-prime.cjs");
const [first = "0", stop, initialUpper, planFile = "index34-two-tail-plan.json"] = process.argv.slice(2);
const plan = JSON.parse(fs.readFileSync(path.join(__dirname, planFile), "utf8"));
const end = stop === undefined ? plan.pairs.length : Math.min(Number(stop), plan.pairs.length);
let upper = initialUpper === undefined ? plan.upper : initialUpper;
for (let index = Number(first); index < end; index++) {
  const row = searchPrefixExtension(plan.level, plan.base_prime_count, plan.base_selected_count,
    plan.pairs[index], upper, 0, Infinity, plan.family_indices);
  console.log(JSON.stringify({pair_index: index, row}));
  upper = row.after;
}
