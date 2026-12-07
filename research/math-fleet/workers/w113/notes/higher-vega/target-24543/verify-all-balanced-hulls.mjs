import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalAdj,blocks,verifySeedForest} from '../capacity-price-cones/generate-price-forest.mjs';
import {maximalPentagonBlowups,balancedCutVertices} from './balanced-cut-vertices.mjs';
import {weightedPentagonMenu} from './weighted-pentagon-menu.mjs';
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url)));
const seed=read('price-forest.json'),A=physicalAdj(),B=blocks({sites:seed.sites},A);
verifySeedForest(seed,A);const parts=maximalPentagonBlowups(B.nb);
const expected=read('all-sharp-cut-summary.json'),vset=new Set();
let occurrences=0,checked=0,maximum=0,largestMass=0;
for(let start=0;start<seed.orbits.length;start+=40){
 const records=read('all-sharp-cut-'+Math.floor(start/40)+'.json');
 for(let off=0;off<Math.min(40,seed.orbits.length-start);off++){
  const index=start+off,code=seed.orbits[index],I=code>>13,U=code%8192;
  const rows=B.base.concat(B.owner(I),B.choices(I,1,10).map(([v,x])=>v&U?x:x.map(k=>-k)),B.fail(I,U));
  const result=balancedCutVertices(B.nb,parts.maximal,rows);
  const policy=weightedPentagonMenu(result.vertices,B.nb,I);
  assert.ok(policy.ok);
  assert.deepEqual(JSON.parse(JSON.stringify({index,I,U,...result,...policy})),records[off]);
  for(const v of result.vertices){vset.add(v.join(','));largestMass=Math.max(largestMass,v.reduce((s,x)=>s+x,0));}
  assert.equal(result.vertices.length,policy.sharp_points);
  occurrences+=policy.sharp_points;maximum=Math.max(maximum,policy.sharp_points);checked+=policy.checked_pairs;
 }
}
const outcome={registered_roots:seed.orbits.length,included_blowup_supports:parts.support_count,maximal_supports:parts.maximal.length,successes:seed.orbits.length,failures:[],corner_appearances:occurrences,maximal_sharp_corners:maximum,within_root_pairs:checked,distinct_corner_vectors:vset.size};
assert.ok(largestMass*largestMass<2147483647);assert.deepEqual(outcome,expected);
console.log(JSON.stringify({node:process.version,largest_primitive_mass:largestMass,...outcome}));
