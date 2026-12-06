#!/usr/bin/env node
'use strict';
const fs=require('node:fs'), path=require('node:path'), assert=require('node:assert/strict');
const read=(name)=>JSON.parse(fs.readFileSync(path.join(__dirname,name),'utf8'));
const w=read('witness.json'), base=read('../two-planes-133/design-2.json');
const edit=read('../two-planes-133/local-augmentation/minimum-repairs.json')[0];
const key=r=>r.slice().sort((a,b)=>a-b).join(',');
const drop=new Set(edit.remove_from_displayed_to_reconstruct_catalogue.map(key));
const catalogue=base.direction_blocks.filter(r=>!drop.has(key(r))).concat(edit.restore_into_displayed_to_reconstruct_catalogue);
const old=new Set(catalogue.map(key)), assigned=new Set(w.direction_blocks.map(key));
const S=new Set(w.section), pairs=new Set();
assert.equal(assigned.size,118);assert.equal(w.parallel_class.length,11);
const all=w.parallel_class.flat();
assert.equal(all.length,66);assert.deepEqual(all.slice().sort((a,b)=>a-b),Array.from({length:66},(_,i)=>i+1));
assert(w.parallel_class.every(r=>assigned.has(key(r))));
for(const r of w.direction_blocks) {
 assert.equal(r.length,6);assert.equal(new Set(r).size,6);
 assert([0,1,3].includes(r.filter(x=>S.has(x)).length));
 for(let i=0;i<6;i++)for(let j=0;j<i;j++){const k=key([r[i],r[j]]);assert(!pairs.has(k));pairs.add(k);}
}
assert.equal(pairs.size,1770);
const newRows=w.direction_blocks.filter(r=>!old.has(key(r)));
const own=Array.from({length:67},()=>new Int16Array(67).fill(-1));
w.direction_blocks.forEach((r,k)=>{for(const x of r)for(const y of r)if(x!==y)own[x][y]=k;});
const seen=new Set(), supports=[], smaller=[];
const triples=r=>{const t=[];for(let i=0;i<6;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)t.push([r[i],r[j],r[k]]);return t;};
function extend(A) {
  const k=key(A);if(seen.has(k))return;seen.add(k);
  const s=new Set(A),counts=w.direction_blocks.map(r=>r.reduce((n,x)=>n+s.has(x),0));
  if(counts.some(n=>n>3))return;
  let best=null;
  const tested=new Set();
  for(let i=0;i<A.length;i++)for(let j=0;j<i;j++){
    const b=own[A[i]][A[j]];
    if(b<0)return;
    if(counts[b]!==2||tested.has(b))continue;
    tested.add(b);if(A.length>=13)return;
    const opts=w.direction_blocks[b].filter(x=>!s.has(x)&&A.every(y=>own[x][y]>=0&&counts[own[x][y]]<3));
    if(!opts.length)return;
    if(best===null||opts.length<best.length)best=opts;
  }
  if(best){for(const x of best)extend([...A,x]);return;}
  (A.length===13?supports:smaller).push(k);
}
let seedCount=0;
for(let i=0;i<newRows.length;i++)for(let j=0;j<i;j++)
  for(const a of triples(newRows[i]))for(const b of triples(newRows[j])){seedCount++;extend([...new Set([...a,...b])]);}
assert.deepEqual(supports,[key(w.section)]);assert(smaller.every(x=>x.split(',').length===7));
const counts=w.parallel_class.map(r=>r.filter(x=>S.has(x)).length);
process.stdout.write(JSON.stringify({directions:66,blocks:118,usedPairs:pairs.size,parallelClassSize:11,classIntersections:counts,
newCatalogueRows:newRows.length,sectionSeeds:seedCount,sectionStates:seen.size,thirteenSupports:supports,properClosedFanoSupportsDuringSearch:smaller},null,2)+'\n');
