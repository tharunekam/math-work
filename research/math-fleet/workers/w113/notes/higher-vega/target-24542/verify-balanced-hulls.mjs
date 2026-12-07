import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalAdj,blocks,verifySeedForest} from '../capacity-price-cones/generate-price-forest.mjs';
import {maximalPentagonBlowups,balancedCutVertices} from '../target-24543/balanced-cut-vertices.mjs';
const base=new URL('./',import.meta.url),read=p=>JSON.parse(readFileSync(new URL(p,base)));
const seed=read('../capacity-price-cones/24542-price-forest.json'),records=read('balanced-24542-root-hulls.json'),A=physicalAdj();
assert.equal(seed.target,24542);verifySeedForest(seed,A);
const B=blocks({sites:seed.sites},A),dim=2**seed.sites.length,parts=maximalPentagonBlowups(B.nb);
const sums=v=>v.reduce((a,b)=>a+b,0),dot=(y,z)=>y.reduce((s,t,i)=>s+t*z[i],0n),vectors=new Set();
let occurrences=0,pairControls=0,tightPairs=0;
assert.equal(records.length,seed.orbits.length);
for(const [index,code]of seed.orbits.entries()){
 const I=Math.floor(code/dim),U=code%dim,r=records[index];
 assert.deepEqual([r.index,r.I,r.U],[index,I,U]);assert.equal(r.ok,true);
 const rows=B.base.concat(B.owner(I),B.choices(I,1,10).map(([m,a])=>m&U?a:a.map(j=>-j)),B.fail(I,U));
 const poly=balancedCutVertices(B.nb,parts.maximal,rows);assert.deepEqual(poly.vertices.map(v=>v.map(x=>x===0?0:x)),r.vertices);assert.equal(poly.intersecting_maximal_supports,r.intersecting_maximal_supports);
 assert.equal(r.vertices.length,r.sharp_points);assert.equal(Object.keys(r.labelsByVector).length,r.vertices.length);
 const selections=r.vertices.map(v=>{
  const y=r.labelsByVector[v.join()];assert.equal(y.length,2);const mass=sums(v);
  assert.ok(v.every(x=>Number.isSafeInteger(x)&&x>=0));vectors.add(v.join());
  return {mass:BigInt(mass),rules:y.map(half=>{
   assert.equal(half.length,v.length);assert.equal(sums(half),mass);assert.ok(half.every((z,k)=>Number.isSafeInteger(z)&&z>=0&&z<=2*v[k]));
   const Y=half.map(BigInt),D=B.nb.map(m=>Y.reduce((s,t,k)=>s+(m>>k&1?t:0n),0n));return {Y,D};
  })};
 });
 let count=0,tight=0;
 for(const [i,q]of selections.entries())for(const t of selections.slice(0,i+1)){
  const cost=dot(q.rules[0].Y,t.rules[0].D)+dot(q.rules[1].Y,t.rules[1].D);
  const gap=8n*q.mass*t.mass-25n*cost;assert.ok(gap>=0n);if(gap===0n)tight++;count++;
 }
 assert.equal(count,r.checked_pairs);assert.equal(tight,r.tight_pairs);
 occurrences+=r.vertices.length;pairControls+=count;tightPairs+=tight;
}
console.log(JSON.stringify({node:process.version,mask:24542,original_signed_orbits:records.length,balanced_supports:parts.support_count,maximal_supports:parts.maximal.length,distinct_vectors:vectors.size,corner_appearances:occurrences,integer_pair_controls:pairControls,tight_controls:tightPairs}));
