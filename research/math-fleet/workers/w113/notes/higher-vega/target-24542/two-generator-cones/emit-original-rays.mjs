import assert from 'node:assert/strict';
import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {physicalAdj,blocks,verifySeedForest} from '../../capacity-price-cones/generate-price-forest.mjs';
import {weightPoly} from '../../minimal-capacity-triangles/capacity_geometry.mjs';
import {clipPoly} from '../../target-22526/replay-positive-cones.mjs';

const dir=process.argv[2];
if(!dir)throw Error('Supply the output directory');
const seed=JSON.parse(readFileSync(new URL('../../capacity-price-cones/24542-price-forest.json',import.meta.url)));
const adjacency=physicalAdj();
verifySeedForest(seed,adjacency);
const polytope=weightPoly(adjacency,24542), blocksForSeed=blocks(seed,adjacency);
assert.equal(seed.target,24542);
assert.deepEqual(seed.sites,polytope.sites);
assert.equal(seed.orbits.length,94);
const neighborhoods=seed.sites.map(i=>seed.sites.reduce((mask,j,k)=>mask|((adjacency[i]>>j&1)<<k),0));
for(const [root,count] of [[7,1765],[85,1618],[87,2426]]){
  const code=seed.orbits[root],owner=code>>12,flag=code&4095;
  const signedRows=blocksForSeed.owner(owner).concat(
    blocksForSeed.choices(owner,1,10).map(([mask,row])=>flag&mask?row:row.map(x=>-x)),
    blocksForSeed.fail(owner,flag));
  const {vertices}=clipPoly(polytope,blocksForSeed.base,signedRows,12000);
  assert.equal(vertices.length,count);
  const rows=blocksForSeed.base.concat(signedRows);
  for(const v of vertices){
    assert.ok(v.every(x=>Number.isSafeInteger(x)&&x>=0));
    assert.ok(v.reduce((s,x)=>s+x,0)>0);
    assert.ok(rows.every(r=>r.reduce((s,c,i)=>s+BigInt(c)*BigInt(v[i]),0n)>=0n));
  }
  const lines=[[vertices.length,seed.sites.length],neighborhoods,...vertices];
  writeFileSync(join(dir,'rays-'+root+'.txt'),lines.map(v=>v.join(' ')).join('\n')+'\n');
}
