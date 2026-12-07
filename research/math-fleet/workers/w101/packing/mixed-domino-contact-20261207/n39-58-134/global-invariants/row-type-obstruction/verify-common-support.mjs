import assert from 'node:assert/strict';
import fs from 'node:fs';
const read=p=>JSON.parse(fs.readFileSync(new URL(p,import.meta.url)));
const inventories=read('../profile-certificates.json').profiles;
const packets=read('./common-support-duals.json');
function matchings(K,limit){
 const combos=[];function rec(j,groups,p){if(p+Math.floor((K.length-j)/2)<limit)return;if(j===K.length){if(p>=limit)combos.push(groups);return;}
 rec(j+1,groups.concat([[K[j]]]),p);if(K[j+1]===K[j]+1)rec(j+2,groups.concat([[K[j],K[j+1]]]),p+1);}
 rec(0,[],0);return combos;
}
let verified=0;
for(const [i,z] of packets.entries()){
 const K=inventories[i].labels;
 assert.equal(z.id,inventories[i].id);
 let max=0;for(let j=0;j<K.length;j++)if(K[j+1]===K[j]+1){max++;j++;}
 assert.equal(z.max,max);
 const lookup=new Map(z.cases.map(c=>[c.paired.join(',')+'|'+c.rotate,c.dual]));
 for(const groups of matchings(K,max)){
  const pairs=groups.filter(g=>g.length===2).map(g=>g[0]), singles=K.length-2*pairs.length;
  for(let rot=0;rot<1<<singles;rot++){
   const key=pairs.join(',')+'|'+rot, dual=lookup.get(key);assert(dual);assert(dual.every(Number.isSafeInteger));
   let next=0;const widths=[],heights=[];
   for(const g of groups){const k=g[0];if(g.length===2){widths.push(2*k+2);heights.push(k+1);}else{const r=(rot>>next++)&1;widths.push(k+r);heights.push(k+1-r);}}
   assert.equal(dual.length,groups.length);
   assert(dual.reduce((s,a,j)=>s+a*heights[j],0)>0);
   // Maximize the integer separator exactly over all available distinct-label profiles of total width 134.
   const dp=Array(135).fill(-Infinity);dp[0]=0;
   for(let j=0;j<widths.length;j++)for(let w=134;w>=widths[j];w--)dp[w]=Math.max(dp[w],dp[w-widths[j]]+dual[j]);
   assert(dp[134]<=0);lookup.delete(key);verified++;
  }
 }
 assert.equal(lookup.size,0);
}
assert.equal(verified,856);console.log('856 exact integer separators verified across all six complementary inventories.');
