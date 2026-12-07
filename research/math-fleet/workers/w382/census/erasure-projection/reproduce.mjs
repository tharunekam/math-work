import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
const read=p=>readFileSync(new URL(p,import.meta.url),'utf8');
const table=read('../balanced21/deletion-crossings.tsv');
assert.equal(createHash('sha256').update(table).digest('hex'),'89f9cc97d12dcd68e6a91865857a2879314e2be32be27e80ccde77356d9a3be4');
const expected=JSON.parse(read('projection.json')),parents=new Set(),fibres=new Map();
for(const line of table.trim().split(/\r?\n/)){
  const [l,r]=line.trim().split(/\s+/).slice(0,2).map(BigInt);
  for(const [x,y] of [[l,r],[r,l]]){
    const pair=(x<<45n)|y;
    if(parents.has(pair))continue;parents.add(pair);
    let right=y,deleted=0;
    while(right){
      const cut=right&-right,key=(x<<45n)|(y^cut);
      fibres.set(key,(fibres.get(key)??0)+1);
      deleted++;right^=cut;
    }
    assert.equal(deleted,21);
  }
}
const counts={};
for(const n of fibres.values())counts[n]=(counts[n]??0)+1;
assert.equal(parents.size,expected.directed_parents);
assert.equal(fibres.size,expected.distinct_directed_21_20);
assert.deepEqual(counts,expected.number_by_directionally_admissible_completion);
console.log(JSON.stringify({ordered_parents:parents.size,distinct_physical_pairs:fibres.size,parents_per_pair:counts}));
