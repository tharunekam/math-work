#!/usr/bin/env node
'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const w=JSON.parse(fs.readFileSync(path.join(__dirname,'witness.json'),'utf8'));
const key=r=>r.slice().sort((a,b)=>a-b).join(',');
const rows=new Set(w.direction_blocks.map(key)), section=new Set(w.section), pairs=new Set(), marked=new Set();
assert.equal(rows.size,100);assert.equal(w.parallel_classes.length,6);
for(const r of w.direction_blocks){
  assert.equal(new Set(r).size,6);assert(r.every(x=>1<=x&&x<=66));
  for(let i=0;i<6;i++)for(let j=0;j<i;j++){const k=key([r[i],r[j]]);assert(!pairs.has(k));pairs.add(k);}
}
const profiles=[];
for(const family of w.parallel_classes){
  assert.equal(family.length,11);assert.deepEqual(family.flat().sort((a,b)=>a-b),Array.from({length:66},(_,i)=>i+1));
  const profile={zero:0,one:0,three:0};
  for(const row of family){
    const k=key(row);assert(rows.has(k)&&!marked.has(k));marked.add(k);
    const n=row.filter(x=>section.has(x)).length;
    assert([0,1,3].includes(n));
    profile[{0:'zero',1:'one',3:'three'}[n]]++;
  }
  profiles.push(profile);
}
const secants=w.direction_blocks.filter(r=>r.filter(x=>section.has(x)).length===3);
assert.equal(secants.length,26);assert.equal(marked.size,66);
const usedSecants=secants.filter(r=>marked.has(key(r))).length;
process.stdout.write(JSON.stringify({directionBlocks:rows.size,directionPairs:pairs.size,parallelClasses:profiles,distinctClassBlocks:marked.size,
  resolvedSecants:usedSecants,otherSecants:26-usedSecants},null,2)+'\n');
