'use strict';
const fs=require('node:fs');
const path=require('node:path');
const assert=require('node:assert/strict');
const root=[0,3,8,26,43,107,161,267];
const row=[0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722];
const load=n=>JSON.parse(fs.readFileSync(path.join(process.argv[2]||__dirname,n),'utf8'));
function sums(row) {
  const used=new Set();
  for(let i=0;i<row.length;i++) for(let j=i;j<row.length;j++) for(let k=j;k<row.length;k++) {
    const s=row[i]+row[j]+row[k];
    if(used.has(s)) return -1;
    used.add(s);
  }
  return used.size;
}
assert.deepEqual(row.slice(0,8),root);
assert.equal(sums(row),1540);
assert(row.every((v,i)=>1125*v<=1111*(i+1)**3));
assert(row.some((v,i)=>1125*v===1111*(i+1)**3));
const eligible=[];
for(let x=268;x<=729;x++) if(sums([...root,x])>0)eligible.push(x);
const q=load('rank21-6339-unit-root8-by-child.json');
assert.deepEqual(q.seed,root); assert.equal(q.target,21); assert.equal(q.status,'COMPLETE');
assert.equal(q.best,null); assert.deepEqual(q.initial,[9262,9261]);
assert.deepEqual([...q.nextCandidates].sort((a,b)=>a-b),eligible);
assert.deepEqual(q.children.map(c=>c.x).sort((a,b)=>a-b),eligible);
for(const child of q.children) {
  assert.deepEqual(child.cutoff,q.initial); assert.deepEqual(child.price,q.initial);
  assert.equal(child.best,null); assert(Number.isSafeInteger(child.nodes)&&child.nodes>0);
}
const nodes=q.children.reduce((s,x)=>s+x.nodes,0);
assert.equal(nodes,312867226);
console.log(JSON.stringify({root,maximum_unit_depth:20,ninth_children:eligible.length,nodes,witness_triples:sums(row)}));
