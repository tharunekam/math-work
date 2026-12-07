import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
import {ordinateRange,orderedTripleControl} from './verify-ordinate-census.mjs';

const all=JSON.parse(readFileSync(new URL('./three-small-ordinates-fibers.json',import.meta.url),'utf8'));
const lower=new Map();
let triples=0, tests=0;
for(let first=1;first<=1000000;first+=25000){
  const chunk=ordinateRange(first,first+24999,3);
  triples+=chunk.factorizations;tests+=chunk.work;
  for(const row of chunk.hits)lower.set(String(row.abc),row.marks);
}
assert.equal(triples,orderedTripleControl(1,1000000));
assert.equal(lower.size,319);
const distribution={};let classes=0, marks=0, rich=0;
for(const entry of all){
  const key=String(entry.abc);
  assert.deepEqual(genericCover(entry.abc),entry);
  const small=entry.marks.filter(([,y])=>BigInt(y)<=1000000n).map(z=>z.map(Number));
  assert.deepEqual(small,lower.get(key));
  assert(lower.delete(key));
  if(small.length>=4)rich++;
  for(const [xx,yy] of entry.marks){
    const x=BigInt(xx),y=BigInt(yy);
    assert.equal(entry.abc.reduce((p,a)=>p*(BigInt(a)*x+1n),1n),y*y);
  }
  distribution[entry.marks.length]=(distribution[entry.marks.length]||0)+1;
  classes+=entry.classes.length; marks+=entry.marks.length;
}
assert.equal(lower.size,0);
assert.deepEqual([all.length,classes,marks,rich,triples,tests],[319,2118,1024,20,444509448,141280177]);
assert.deepEqual(distribution,{3:258,4:55,5:6});
console.log(JSON.stringify({curves:all.length,classes,marks,rich,distribution,triples,tests}));
