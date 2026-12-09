"use strict";
const fs = require("fs");
const path = require("path");
const {searchPrefixExtension} = require("./search-least-next-prime.cjs");
const plan = JSON.parse(fs.readFileSync(path.join(__dirname, "index34-two-tail-plan.json"), "utf8"));
const [first = "0", stop = String(plan.pairs.length), initialUpper = plan.upper] = process.argv.slice(2);
let upper = initialUpper;
for (let index = Number(first); index < Math.min(Number(stop), plan.pairs.length); index++) {
  const row = searchPrefixExtension(plan.level, plan.base_prime_count, plan.base_selected_count,
    plan.pairs[index], upper, 0, Infinity, plan.family_indices);
  console.log(JSON.stringify({pair_index: index, row}));
  upper = row.after;
}
