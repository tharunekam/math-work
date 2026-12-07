import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {encode16,admissible} from './formula.mjs';
import {solveCNF} from './solve.mjs';
import {verifyRUP} from './check-rup.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),'utf8'));
const expected=read('case-receipts.json'),C=encode16(),words=admissible();
assert.deepEqual([C.vars,C.clauses.length,words.length],[1925,26849,990]);
const start=Number(process.argv[2]??0),end=Number(process.argv[3]??words.length);
assert.ok(Number.isInteger(start)&&Number.isInteger(end)&&start>=0&&start<=end&&end<=words.length);
const bits=Array.from({length:14},(_,i)=>C.ids.get('o'+[i,i+1,i+2].join(',')));
for(let j=start;j<end;j++){
  const mask=words[j],units=bits.map((v,i)=>mask>>i&1?v:-v);
  const result=solveCNF(C.vars,C.clauses,units,60000,17+j);
  assert.equal(result.unsat,true);
  const work=verifyRUP(C.vars,C.clauses,units,result.proof);
  assert.deepEqual([j,mask,result.conflicts,result.decisions,result.proof.reduce((n,c)=>n+c.length,0),work],expected[j]);
}
console.log(JSON.stringify({completedCases:end-start,totalCases:words.length}));
