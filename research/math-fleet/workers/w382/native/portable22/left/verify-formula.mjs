import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {buildCentralFormula,verifyCentral} from '../../../census/opposed20/capacity/crossing_window.mjs';
import {verifySmallBoards} from '../../../census/opposed20/capacity/capacity_cnf.mjs';
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8'));
const caps=read('../../../checker/forward-capacities-45.json').capacities;
for(let n=46;n<=82;n++){
  let bound=40;
  for(let j=1;j<n;j++)bound=Math.min(bound,caps[j]+caps[n-j]);
  caps.push(bound);
}
const original=read('central22.json');
assert.deepEqual(caps,original.capacities);
const f=buildCentralFormula(45,22,19,caps);
assert.equal(f.tags.length,original.variables);assert.equal(f.rows.length,original.clauses);
assert.equal(createHash('sha256').update(f.dimacs).digest('hex'),original.sha256);
const audited=verifyCentral(f);assert.equal(audited.feasible_count_tests,original.feasible_count_tests);
const small=verifySmallBoards((w,l,r)=>buildCentralFormula(w,l,r,caps.slice(0,w+1)),verifyCentral);
assert.equal(small.boards,original.explicit_small_models);
console.log(JSON.stringify({variables:f.tags.length,clauses:f.rows.length,source:original.sha256,...audited,small:small.boards}));
