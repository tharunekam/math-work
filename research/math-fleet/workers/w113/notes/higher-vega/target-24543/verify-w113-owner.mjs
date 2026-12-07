import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalAdj,verifySeedForest} from '../capacity-price-cones/generate-price-forest.mjs';
import {weightPoly} from '../minimal-capacity-triangles/capacity_geometry.mjs';
import {verifyPhysicalRoot} from './verified-physical-root.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),'utf8'));
const id=Number(process.argv[2]), summary=read('owners/owner-'+id+'.json');
const seed=read('price-forest.json'), adj=physicalAdj(), p=weightPoly(adj,24543);
const roots=verifySeedForest(seed,adj).residuals;
const indices=roots.flatMap((v,j)=>v.I===id?[j]:[]);
assert.ok(indices.length);assert.deepEqual(indices,summary.root_indices);
assert.deepEqual(indices.map(j=>roots[j].U),summary.eligible_masks);
assert.deepEqual(seed.sites.filter((_,k)=>(id>>k)&1),summary.physical_sites);
const checked=indices.map(index=>{
  const tree=read('checkpoints/root-'+index+'.json');
  assert.deepEqual([tree.index,tree.I,tree.U],[index,id,roots[index].U]);
  const actual=verifyPhysicalRoot(tree,p,seed,adj);
  assert.equal(actual.pending,undefined);
  assert.deepEqual(actual,read('checkpoints/receipt-'+index+'.json'));
  return actual;
});
const totals={};
for(const k of ['representatives','physicalCones','leaves','splits','rays','controls','terms','pulls','pyramids'])
  totals[k]=checked.reduce((s,r)=>s+(r[k]||0),0);
const bisections=checked.reduce((total,r)=>total+(r.edgeBisections||0),0);
if(bisections)totals.edgeBisections=bisections;
totals.largest=Math.max(...checked.map(r=>r.largest));
assert.deepEqual(totals,summary.totals);
console.log(JSON.stringify({owner:id,indices,totals}));
