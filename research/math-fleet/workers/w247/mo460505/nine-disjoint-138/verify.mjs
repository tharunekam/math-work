import assert from 'node:assert/strict';
import fs from 'node:fs';
import {createHash} from 'node:crypto';

const original=fs.readFileSync(new URL('../catalogue-extremal-projections/known-designs.txt',import.meta.url),'utf8');
const allRows=original.trim().split(/\n/).map(row=>row.trim().split(/\s+/).map(Number));
assert.equal(allRows.length,429);
const models=[0,1,2].map(i=>allRows.slice(i*143,(i+1)*143));
const witnesses=JSON.parse(fs.readFileSync(new URL('packings.json',import.meta.url),'utf8'));
const pair=(x,y)=>Math.min(x,y)*67+Math.max(x,y);
function pairsOf(rows){
  const seen=new Set();
  for(const row of rows){
    assert.equal(row.length,6);
    assert.equal(new Set(row).size,6);
    assert(row.every(x=>Number.isInteger(x)&&x>=1&&x<=66));
    for(let j=1;j<6;j++)for(let i=0;i<j;i++){
      const key=pair(row[i],row[j]);
      assert(!seen.has(key),'repeated direction pair');
      seen.add(key);
    }
  }
  return seen;
}
function countDisjoint(rows){
  const disjoint=rows.map(r=>rows.map(s=>r.every(x=>!s.includes(x))));
  const counts=[1], stack=[];
  function visit(candidates){
    for(let k=0;k<candidates.length;k++){
      const id=candidates[k];
      stack.push(id);
      counts[stack.length]=(counts[stack.length]??0)+1;
      visit(candidates.slice(k+1).filter(j=>disjoint[id][j]));
      stack.pop();
    }
  }
  visit(rows.map((_,i)=>i));
  return counts;
}
function countSixCliques(seen){
  let complete=0;
  function extend(depth,choices){
    if(depth===6){complete++;return;}
    for(let i=0;i+6-depth<=choices.length;i++){
      const x=choices[i];
      extend(depth+1,choices.slice(i+1).filter(y=>!seen.has(pair(x,y))));
    }
  }
  extend(0,Array.from({length:66},(_,i)=>i+1));
  return complete;
}
assert.equal(models.length,3);
const enumerators=models.map((rows,i)=>{
  assert.equal(rows.length,143);
  assert.equal(pairsOf(rows).size,2145);
  const counts=countDisjoint(rows);
  assert.equal(counts.length-1,[7,8,8][i]);
  console.log('Catalogue design',i+1,'disjoint-block counts',counts.join(','));
  return counts;
});
assert.deepEqual(enumerators.map(c=>c[7]),[7735,8710,9958]);
assert.deepEqual(enumerators.map(c=>c[8]??0),[0,286,234]);
const rowKey=r=>r.slice().sort((a,b)=>a-b).join(',');
for(const witness of witnesses){
  const orig=models[witness.source_design-1];
  const rows=witness.blocks;
  assert.equal(rows.length,138);
  const seen=pairsOf(rows);
  assert.equal(seen.size,2070);
  assert.equal(2145-seen.size,75);
  const reconstructed=orig.filter((r,i)=>!witness.removed_row_indices.includes(i+1)).concat([witness.new_block]);
  assert.deepEqual(rows.map(rowKey).sort(),reconstructed.map(rowKey).sort());
  const spread=witness.disjoint_blocks;
  assert.equal(spread.length,9);
  assert.equal(new Set(spread.flat()).size,54);
  assert(spread.every(r=>rows.some(s=>rowKey(r)===rowKey(s))));
  assert.equal(countSixCliques(seen),0);
  console.log('Source',witness.source_design,': nine disjoint blocks; 75 uncovered pairs; no appendable block.');
}
console.log('Input SHA-256',createHash('sha256').update(original).digest('hex'));
