import assert from 'node:assert/strict';
import fs from 'node:fs';
const seen=new Set(),tot=[0,0,0,0];
for(const start of [0,12,24,36,48,60,72,84]){
 const file='two-cover-'+String(start).padStart(2,'0')+'.json';
 const qs=JSON.parse(fs.readFileSync(new URL(file,import.meta.url)));
 for(const {index,rows}of qs){assert(!seen.has(index));seen.add(index);
   assert(rows.length>0 && rows.every((r,i)=>r.length===4 && r[0]>=0&&r[0]<400&&(!i||r[0]>rows[i-1][0])));
   for(const r of rows){tot[0]++;for(let j=1;j<4;j++)tot[j]+=r[j];}
 }
}
assert.deepEqual([...seen].sort((a,b)=>a-b),Array.from({length:95},(_,i)=>i));
assert.deepEqual(tot,[10784,261039924,4246992,260042738]);
console.log(JSON.stringify({matrices:seen.size,anchors:tot[0],attempts:tot[1],partialCharts:tot[2],dead:tot[3]}));
