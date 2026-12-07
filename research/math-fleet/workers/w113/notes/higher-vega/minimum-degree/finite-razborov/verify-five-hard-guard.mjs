import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const J=JSON.parse(readFileSync(new URL('verified-jin.json',import.meta.url),'utf8')).data;
const hard=[417,834,676,360,720];
const popcount=n=>Array.from(n.toString(2)).filter(c=>c==='1').length;
const rows=[];
for(let m=0;m<2048;m++){
 if(J.edges.some(([i,j])=>((m>>i)&1)&&((m>>j)&1)))continue;
 const markNeighbors=popcount(m&1023), freeWitnesses=hard.filter(h=>(m&h)===0);
 const bound=markNeighbors+freeWitnesses.length;
 assert(bound<=5);
 rows.push({m,markNeighbors,freeWitnesses,bound});
}
assert.equal(rows.length,103);
for(const h of hard)assert.equal(rows.find(r=>r.m===h).bound,4);
const hist=Array(6).fill(0);
for(const r of rows)hist[r.bound]++;
console.log(JSON.stringify({physical_marks:'original indices 0 through 9',compulsory_hard_masks:hard,
 score_distribution:hist,tight:rows.filter(r=>r.bound===5).map(r=>r.m),rows},null,2));

