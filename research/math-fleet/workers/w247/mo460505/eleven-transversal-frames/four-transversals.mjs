import assert from 'node:assert/strict';
import fs from 'node:fs';
import {c11Pairs} from './frames.mjs';
import {c11matrices,fastMatrices,affineSets,buildKAllowed,kProfileDomain,alignC11,coverC11Profiles} from './orbit-profiles.mjs';
const expected=JSON.parse(fs.readFileSync(new URL('four-receipt.json',import.meta.url),'utf8'));
const raw=c11matrices(4,'B',10000);assert(!raw.trunc);assert.equal(raw.out.length,1320);
const classes=fastMatrices(raw.out);
assert.deepEqual(classes,expected.classes);
const types=affineSets(4),pairColumns=c11Pairs(),all=[];
for(const {m} of classes.filter(c=>!c.m.some(r=>r.every(n=>n===1)))){
 const L=buildKAllowed(m,4),rows=[];
 for(const {r:T} of types){
  const mask=T.reduce((z,x)=>z|1<<x,0),rel=L.table[5][4].get(mask);let settings=0,pairwise=0,nodes=0;
  if(rel)for(let a=0;a<20;a++)for(let b=0;b<20;b++)if(rel[a]>>b&1){
   const s=kProfileDomain(L,T,5,4,1e6,[20*a+b,20*a+b+1]);assert.equal(s.stats.trunc,0);
   settings++;nodes+=s.stats.nodes;pairwise+=s.solutions.length;
   for(const x of s.solutions){
    assert.equal(alignC11(L,x),null);
    assert.equal(coverC11Profiles(L,x,pairColumns),null);
   }
  }
  rows.push({T,settings,nodes,pairwise,assembled:0});
 }
 all.push(rows);
}
assert.deepEqual(all,expected.tests);
console.log(JSON.stringify(all.map(rows=>rows.reduce((s,r)=>s+r.pairwise,0))));
