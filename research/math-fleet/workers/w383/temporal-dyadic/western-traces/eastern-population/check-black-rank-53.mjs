#!/usr/bin/env node
// All possible bit streams are covered by the two recursive branches.
import fs from 'node:fs';
const table = JSON.parse(fs.readFileSync(new URL('eastern-black-rank-53.json',import.meta.url),'utf8'));
const {root,leaf,nodes} = table;
if (root !== 10815 || leaf !== 73 || nodes.length !== 10743) throw Error('unexpected table');
for (let i=0;i<nodes.length;i++) {
  for(const child of nodes[i]) if (!Number.isSafeInteger(child) || child<0 || child>=leaf+i)
    throw Error('rank DAG is malformed');
}
const advance=(id,bit)=>id<leaf?id:nodes[id-leaf][bit];
const update=(l,c,r)=>l^(c|r);
let leavesChecked=0, nodesChecked=0, maxBits=0;
function verify(s,y,l,c,cost,budget,known) {
  nodesChecked++;
  maxBits=Math.max(maxBits,known);
  if (s<leaf && y<leaf) {
    leavesChecked++;
    if (cost+y>budget+s) throw Error('one-step population inequality failed');
    return;
  }
  if(known>=37) throw Error('rank not resolved at the stated width');
  for(const r of [0,1]) verify(advance(s,r),advance(y,update(l,c,r)),c,r,cost,budget,known+1);
}
for (const b of [0,1]) for(const a1 of [0,1]) for(const a2 of [0,1]) {
  verify(advance(advance(root,a1),a2),advance(root,update(b,a1,a2)),a1,a2,9*a2,53*b,2);
}
console.log(JSON.stringify({leavesChecked,nodesChecked,maxBits,endpoint:leaf-1}));
