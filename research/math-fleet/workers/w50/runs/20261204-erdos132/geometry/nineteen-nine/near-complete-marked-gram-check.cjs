'use strict';
const fixtures = require('./diameter-trapezoid-products-check.cjs');
const {nearCompleteGram} = require('./near-complete-marked-gram.cjs');

function run() {
 let checked = 0, relaxations = 0;
 const result = fixtures.run((n, rankCount, edges, domains, label) => {
  const check = nearCompleteGram(n);
  if (!check(domains.slice()).ok) throw Error('physical fixture rejected ' + label);
  for (let pass = 0; pass < 3; pass++) {
   const relaxed = domains.slice();
   for (let j = pass; j < relaxed.length; j += Math.max(1, Math.floor(relaxed.length / 3))) {
    relaxed[j] = (1 << rankCount) - 1;
   }
   const verdict = check(relaxed);
   if (!verdict.ok || relaxed.some((mask, i) => !(mask & domains[i]))) {
    throw Error('physical rank removed ' + label);
   }
   relaxations++;
  }
  checked++;
 });
 return {...result, fixtures:checked, relaxations};
}
module.exports = {run};
if (require.main === module) console.log(JSON.stringify(run()));
