'use strict';
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const {family,audit,packedLink} = require('./source.cjs');
const parents = [274,275].flatMap(edgeCount => fs.readFileSync(path.join(__dirname,'ordinary'+edgeCount+'.txt'),'ascii')
  .trim().split(/\s+/).map((word,id)=>({edgeCount,id,word})));
const target = Number(process.argv[2]), start = Number(process.argv[3]), end=Number(process.argv[4]);
assert([336,337].includes(target) && Number.isInteger(start) && Number.isInteger(end) && start>=0 && start<end && end<=parents.length);
for(let i=start;i<end;i++){
  const {edgeCount,id,word}=parents[i],parent=family(15,word);
  audit(parent,Array(15).fill(0));
  assert.equal(parent.e,edgeCount);
  const {nodes,omissions}=packedLink(parent,target);
  process.stdout.write(JSON.stringify({edgeCount,id,target,nodes,omissions})+'\n');
}
