import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {encodeTwoSteps} from './formula.mjs';
import {admissible} from '../formula.mjs';
import {solveCNF} from '../solve.mjs';
import {verifyRUP} from '../check-rup.mjs';

const {vars,clauses,ids} = encodeTwoSteps();
assert.deepEqual([vars,clauses.length],[1918,23733]);
const masks = admissible(15);
assert.equal(masks.length,570);
const expected = JSON.parse(readFileSync(new URL('./receipts.json',import.meta.url),'utf8'));
const start = Number(process.argv[2] ?? 0);
const end = Number(process.argv[3] ?? masks.length);
assert.ok(Number.isInteger(start) && Number.isInteger(end) && 0 <= start && start <= end && end <= masks.length);
for (let index=start;index<end;index++) {
  const mask=masks[index];
  const units=Array.from({length:13},(_,i) => {
    const literal=ids.get('o'+[i,i+1,i+2].join(','));
    return ((mask>>i)&1) ? literal : -literal;
  });
  const result=solveCNF(vars,clauses,units,15000,7);
  assert.equal(result.unsat,true);
  const propagations=verifyRUP(vars,clauses,units,result.proof);
  const literals=result.proof.reduce((sum,c) => sum+c.length,0);
  assert.deepEqual([mask,result.conflicts,result.decisions,literals,propagations],expected.cases[index]);
}
console.log(JSON.stringify({start,end,checked:end-start}));
