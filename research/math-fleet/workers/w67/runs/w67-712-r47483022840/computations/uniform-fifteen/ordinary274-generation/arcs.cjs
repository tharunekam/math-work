'use strict';
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const {family, audit, rowBoundProof,pop} = require('./source.cjs');
const words = fs.readFileSync(path.join(__dirname,'ordinary274.txt'),'ascii').trim().split(/\s+/);
for(const [id,word] of words.entries()){
  const parent = family(15,word);
  assert.equal(parent.e,274);
  const cap = rowBoundProof(parent,76);
  assert.equal(cap.witness,null);
  let value=75,solution;
  const calls = {76:cap.calls};
  for(;value>=0;--value) {
    const outcome = rowBoundProof(parent,value);
    calls[value]=outcome.calls;
    if(outcome.witness) {solution=outcome.witness;break;}
  }
  assert(solution);
  audit(parent,solution);
  assert.equal(solution.reduce((t,m)=>t+pop[m],0),value);
  process.stdout.write(JSON.stringify({id,value,solution,calls})+'\n');
}
