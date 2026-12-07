import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {encodeTwoSteps,admissibleMasks} from './formula.mjs';
import {verifyOccurrenceRUP} from './check-occurrence.mjs';
import {solveCNF} from '../../solve.mjs';
import {verifyRUP} from '../../check-rup.mjs';

const {vars,clauses,ids}=encodeTwoSteps();
assert.deepEqual([vars,clauses.length],[1918,23729]);
const masks=admissibleMasks();
assert.equal(masks.length,1712);
const report=JSON.parse(readFileSync(new URL('./receipts.json',import.meta.url),'utf8'));
const audited=JSON.parse(readFileSync(new URL('./independent.json',import.meta.url),'utf8'));
const previous=new Map(audited.rows.map(([i,kind,steps])=>[i,{kind,steps}]));
const start=Number(process.argv[2]??0), end=Number(process.argv[3]??masks.length);
const chosen=process.argv[4]??'recorded';
assert.ok(['recorded','occurrences','watches'].includes(chosen));
assert.ok(Number.isInteger(start)&&Number.isInteger(end)&&0<=start&&start<=end&&end<=masks.length);
let total=0;
for (let i=start;i<end;i++) {
  const mask=masks[i];
  const units=Array.from({length:13},(_,j)=>ids.get('o'+[j,j+1,j+2].join(','))*((mask>>j)&1?1:-1));
  const answer=solveCNF(vars,clauses,units,20000,7);
  assert.equal(answer.unsat,true);
  const size=answer.proof.reduce((sum,c)=>sum+c.length,0);
  assert.deepEqual([i,mask,answer.conflicts,answer.decisions,size],report.rows[i]);
  const entry=previous.get(i);
  const kind=chosen==='recorded' ? (entry?.kind??'watches') : chosen;
  const check=kind==='occurrences' ? verifyOccurrenceRUP : verifyRUP;
  const steps=check(vars,clauses,units,answer.proof);
  if (entry?.kind===kind) assert.equal(steps,entry.steps);
  total+=steps;
}
console.log(JSON.stringify({start,end,verified:end-start,propagations:total}));
