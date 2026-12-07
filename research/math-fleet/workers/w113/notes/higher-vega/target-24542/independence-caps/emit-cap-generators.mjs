import assert from 'node:assert/strict';
import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {physicalAdj,blocks,verifySeedForest} from '../../capacity-price-cones/generate-price-forest.mjs';
import {weightPoly} from '../../minimal-capacity-triangles/capacity_geometry.mjs';
import {clipPoly} from '../../target-22526/replay-positive-cones.mjs';

const folder=process.argv[2],cert=JSON.parse(readFileSync(process.argv[3]));
const forest=JSON.parse(readFileSync(new URL('../../capacity-price-cones/24542-price-forest.json',import.meta.url)));
const adjacency=physicalAdj(),poly=weightPoly(adjacency,24542),B=blocks(forest,adjacency);
verifySeedForest(forest,adjacency);
assert.equal(forest.target,24542);
const neighborhoods=forest.sites.map(i=>forest.sites.reduce((s,j,k)=>s|((adjacency[i]>>j&1)<<k),0));
function compare(a,b){for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;}
for(const [id,r] of Object.entries(cert)){
  const code=forest.orbits[Number(id)],I=code>>12,U=code&4095,[num,den]=r.cap;
  const extra=B.owner(I).concat(B.choices(I,1,10).map(([m,row])=>m&U?row:row.map(x=>-x)),B.fail(I,U));
  const cap=forest.sites.map((_,i)=>num-den*((I>>i)&1));
  const {vertices}=clipPoly(poly,B.base,extra.concat([cap]),20000);
  assert.equal(vertices.length,r.checked.rays);
  for(const v of vertices)for(const row of B.base.concat(extra,[cap])){
    const z=row.reduce((s,c,i)=>s+BigInt(c)*BigInt(v[i]),0n);assert.ok(z>=0n);
  }
  vertices.sort(compare);
  const lines=[[vertices.length,12],neighborhoods,...vertices];
  writeFileSync(join(folder,id+'.txt'),lines.map(w=>w.join(' ')).join('\n')+'\n');
}
