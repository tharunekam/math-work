import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
import {root} from '../../projective-grids/complete-three-fibers.mjs';
const read=async n=>JSON.parse(await readFile(new URL(n,import.meta.url),'utf8'));
const rows=await read('./three-of-five-classes.json');
const data=await read('../all-five-twist-pools/twist-inputs.json');
let tests=0; const hits=new Set();
for(const [i,group]of rows.entries()){
 for(let j=0;j<10;j++){
  const records=group.slice(3*j,3*j+3), heights=records[0].H;
  assert.ok(records.every(row=>JSON.stringify(row.H)===JSON.stringify(heights)));
  const pool=[...new Set(records.flatMap(row=>row.solutions))].map(BigInt).sort((a,b)=>a<b?-1:1);
  for(let z=2;z<pool.length;z++)for(let y=1;y<z;y++)for(let x=0;x<y;x++){
   tests++;
   const a=[pool[x],pool[y],pool[z]];
   if(String(a)===String(data.shapes[i].abc))continue;
   if(heights.every(t=>{const v=a.reduce((s,n)=>s*(1n+n*BigInt(t)),1n);return root(v)**2n===v;}))hits.add(String(a));
  }
 }
}
assert.equal(tests,116);
assert.deepEqual([...hits].sort(),['1,28440881,50555242668840','1,97,17480760']);
for(const file of ['dual-17480760.json','dual-50555242668840.json']){
 const v=await read('./'+file);assert.deepEqual(genericCover(v.abc),v);assert.equal(v.marks.length,3);
}
console.log('All 110 coefficient pools and both complete four-class fibers passed');
