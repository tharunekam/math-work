'use strict';
const fixtures = require('./diameter-trapezoid-products-check.cjs');
const {diameterSixPoint} = require('./diameter-six-point-equality.cjs');

function run() {
 const fullWord = '357998764357998763589987378998678992456245242';
 const fullDiameters = [];
 let serial = 0;
 for (let a = 0; a < 10; a++) for (let b = a + 1; b < 10; b++) {
  if (fullWord[serial++] === '9') fullDiameters.push([a,b]);
 }
 if (diameterSixPoint(10, fullDiameters)([...fullWord].map(x => 1 << (+x-1))).ok) {
  throw Error('H253 counterexample retained');
 }
 let checked = 0, relaxations = 0, withPatterns = 0, totalPatterns = 0;
 fixtures.run((n, rankCount, edges, domains, label) => {
  const check = diameterSixPoint(n, edges, rankCount);
  withPatterns += Number(check.patternCount > 0);
  totalPatterns += check.patternCount;
  if (!check(domains.slice()).ok) throw Error('physical fixture rejected ' + label);
  for (let pass = 0; pass < 3; pass++) {
   const relaxed = domains.slice();
   for (let j = pass; j < relaxed.length; j += Math.max(1, Math.floor(relaxed.length / 3))) {
    relaxed[j] = (1 << rankCount) - 1;
   }
   if (!check(relaxed).ok || relaxed.some((mask,i) => !(mask & domains[i]))) {
    throw Error('physical rank removed ' + label);
   }
   relaxations++;
  }
  checked++;
 });

 // Exhaust every two-value domain of the eight distinguished pair ranks.
 // The other three nondiameter pairs retain both values.
 const diameters = [[0,2],[1,4],[2,4],[2,5]];
 const check = diameterSixPoint(6, diameters, 3);
 const edge = Array.from({length:6}, () => []);
 serial = 0;
 for (let a = 0; a < 6; a++) for (let b = a + 1; b < 6; b++) {
  edge[a][b] = edge[b][a] = serial++;
 }
 const fixed = new Set(diameters.map(([a,b]) => edge[a][b]));
 const free = Array.from({length:15}, (_,j) => j).filter(j => !fixed.has(j));
 const patterns = [[0,1,2,3,4,5],[5,1,2,3,4,0]].map(([A,B,C,P,E,F]) => ({
  L:[edge[A][P],edge[B][P],edge[B][F]],
  S:[edge[A][B],edge[C][P]],
  T:[edge[A][F],edge[P][E]],
  target:edge[B][C]
 }));
 const legal = [];
 for (let mask = 0; mask < 1 << free.length; mask++) {
  const word = Array(15).fill(4);
  free.forEach((e,k) => word[e] = 1 << ((mask >> k) & 1));
  const equal = indices => indices.every(e => word[e] === word[indices[0]]);
  if (patterns.every(p => !equal(p.L) || !equal(p.S) || !equal(p.T) ||
      word[p.target] === word[p.T[0]])) legal.push(word);
 }
 const first = patterns[0], active = [...first.L,...first.S,...first.T,first.target];
 let changed = 0, rejected = 0;
 for (let value = 0; value < 3 ** active.length; value++) {
  const before = Array(15).fill(3);
  for (const e of fixed) before[e] = 4;
  let digits = value;
  for (const e of active) {
   before[e] = digits % 3 + 1;
   digits = Math.floor(digits / 3);
  }
  const after = before.slice(), verdict = check(after);
  if (verdict.ok && !verdict.changed) continue;
  changed += Number(verdict.changed || false);
  rejected += Number(!verdict.ok);
  for (const word of legal) if (word.every((bit,e) => before[e] & bit)) {
   if (!verdict.ok || word.some((bit,e) => !(after[e] & bit))) {
    throw Error('unsupported domain removal ' + value);
   }
  }
 }
 return {
  H253Rejected:true, fixtures:checked, relaxations, withPatterns, totalPatterns,
  domainAssignments:3 ** active.length, logicalCompletions:legal.length,
  changed, rejected, passed:true
 };
}
module.exports = {run};
if (require.main === module) console.log(JSON.stringify(run()));
