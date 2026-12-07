import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {twoStep,admissible} from './formula.mjs';
import {solveCNF} from '../../solve.mjs';
import {verifyRUP} from '../../check-rup.mjs';
const read=f=>JSON.parse(readFileSync(new URL(f,import.meta.url),'utf8'));
const cases=read('cases.json'),words=admissible(15,false),C=twoStep();
assert.equal(C.vars,1902);
assert.equal(C.clauses.length,12599);
assert.deepEqual(cases.map(r=>r[0]),words);
assert.equal(words.length,1712);
const variables=Array.from({length:13},(_,i)=>C.ids.get('o'+[i,i+1,i+2].join(',')));
const start=Number(process.argv[2]??0),end=Number(process.argv[3]??words.length);
assert.ok(Number.isInteger(start)&&Number.isInteger(end)&&0<=start&&start<=end&&end<=words.length);
for(let i=start;i<end;i++){
 const units=variables.map((v,j)=>words[i]>>j&1?v:-v);
 const result=solveCNF(C.vars,C.clauses,units,200000,17+i);
 assert.equal(result.unsat,true);
 const work=verifyRUP(C.vars,C.clauses,units,result.proof);
 assert.deepEqual([words[i],true,result.conflicts,result.decisions,work],cases[i]);
}
console.log(JSON.stringify({start,end,total:words.length}));
