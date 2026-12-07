/** Verify the exact extremum at width 84 and return every 39-point board. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {halfCatalogue} from './enumerate.mjs';
import {oppositeCounter} from './opposite.mjs';

const result=JSON.parse(readFileSync(new URL('sharp.json',import.meta.url),'utf8'));
const count=oppositeCounter();
const rows=new Float64Array(result.domain_size);
const boards=new Set();
const table={};
const nodes={};
let visited=0;
function record(word,p,total){
  const target=total-p;
  const key=p+'/'+total;
  const q=count(word,target,opposite=>{
    if(total!==39)return;
    const mask=BigInt(word)+(BigInt(opposite)<<42n);
    let mirror=0n;
    for(let i=0n;i<84n;i++)mirror=2n*mirror+((mask>>i)&1n);
    boards.add(mask.toString());
    boards.add(mirror.toString());
  });
  nodes[key]=(nodes[key]??0)+q.nodes;
  table[key]=(table[key]??0)+q.answers;
}
halfCatalogue(42,20,(word,population)=>{
  assert.ok(visited<rows.length);
  rows[visited++]=word;
  record(word,population,39);
  record(word,population,40);
  if(population>=21)record(word,population,38);
});
assert.equal(visited,rows.length);
rows.sort();
const digest=createHash('sha256'),page=Buffer.alloc(8*8192);
for(let offset=0;offset<rows.length;offset+=8192){
  const n=Math.min(8192,rows.length-offset);
  for(let i=0;i<n;i++){
    const w=rows[offset+i];
    if(offset+i)assert.ok(w>rows[offset+i-1]);
    page.writeBigUInt64LE(BigInt(w),8*i);
  }
  digest.update(page.subarray(0,8*n));
}
assert.equal(digest.digest('hex'),result.domain_sha256);
assert.deepEqual(table,result.oriented_completions);
assert.deepEqual(nodes,result.opposite_search_nodes);
const ordered=[...boards].map(BigInt).sort((a,b)=>a<b?-1:1);
assert.deepEqual(ordered.map(String),result.extremal_boards);
for(const w of ordered){
  assert.equal(w.toString(2).replaceAll('0','').length,39);
  for(let d=1n;3n*d<84n;d++)assert.equal(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)),0n);
}
assert.ok(ordered.length>0&&Object.entries(table).filter(([k])=>k.endsWith('/40')).every(([,v])=>v===0));
console.log(JSON.stringify({domain:rows.length,extremum:39,extremal_boards:ordered.length,oriented:table}));
