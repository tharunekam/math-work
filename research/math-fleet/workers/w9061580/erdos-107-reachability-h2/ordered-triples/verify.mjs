import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {encode,admissible,reverseWord} from './formula.mjs';
import {solveCNF} from '../solve.mjs';
import {verifyRUP} from '../check-rup.mjs';
import {violations} from './literal-chains.mjs';
const mode=process.argv[2]??'centered',start=Number(process.argv[3]??0);
assert.ok(['sixteen','centered','fifteen'].includes(mode));
const n=mode==='fifteen'?15:16,central=mode==='centered',C=encode(n,central);
const all=admissible(n,central);
const words=central?all:all.filter(w=>w<=reverseWord(w,n-2));
const rows=JSON.parse(readFileSync(new URL(mode+'.json',import.meta.url),'utf8'));
const end=Number(process.argv[4]??rows.length);
assert.equal(rows.length,words.length);
assert.ok(Number.isInteger(start)&&Number.isInteger(end)&&start>=0&&start<=end&&end<=rows.length);
const vars=Array.from({length:n-2},(_,i)=>C.ids.get('o'+[i,i+1,i+2].join(',')));
for(let i=start;i<end;i++){
  const w=words[i],units=vars.map((v,j)=>w>>j&1?v:-v);
  const isFifteen=mode==='fifteen', row=rows[i];
  assert.equal(row[0],w);
  if(isFifteen&&row[1]===false){
    const table=row[4];assert.equal(table.length,455);
    for(let k=0;k<vars.length;k++)assert.equal(Number(table[vars[k]-1]),w>>k&1);
    const z=violations(n,table);
    assert.deepEqual([z.positive5,z.negative6,z.separate44,z.separate35],[0,0,0,0]);
    continue;
  }
  const result=solveCNF(C.vars,C.clauses,units,isFifteen?40000:central?120000:150000,17+i);
  assert.equal(result.unsat,true);
  const work=verifyRUP(C.vars,C.clauses,units,result.proof);
  if(isFifteen)assert.deepEqual([w,true,result.conflicts,result.decisions,work],row);
  else assert.deepEqual([w,result.conflicts,result.decisions,result.proof.reduce((s,c)=>s+c.length,0),work],row);
}
console.log(JSON.stringify({mode,checked:end-start,total:words.length}));
