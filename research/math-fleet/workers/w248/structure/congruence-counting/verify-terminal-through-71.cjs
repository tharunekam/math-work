'use strict';
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function verify(replay=false){
 const out=[];
 for(const K of [34,35]){
   const input=require('./reflected-inventory-'+K+'.json');
   if(replay&&!equal(input,require('./reflected-inventory-34-35.cjs').inventory(K)))throw Error('inventory');
   const {raw,spec,connected}=input;
   if(spec.K!==K||connected.K!==K||connected.cap!==2*K-1||connected.stats.withBoth||Object.values(connected.rows).some(r=>r[3]||r[4]))throw Error('connected');
   const counts=[0,0,0,0,0];for(const z of spec.combos){if(z.parts.length<2||z.parts.length>4||z.parts.reduce((a,b)=>a+b,0)!==K||z.sizes.reduce((a,b)=>a+b,0)+z.budget!==2*K-1)throw Error('spectrum');counts[z.parts.length]++;}
   const options=spec.combos.filter(z=>z.parts.length===2);
   const pieces=require('./terminal-pairs-'+K+'.json');let next=0,total=0,close=0,shapePairs=0,withRot=0;
   for(const shard of pieces){
     if(shard.K!==K||shard.start!==next||shard.end<=next||shard.end>options.length)throw Error('shard coverage');
     if(replay&&!equal(shard,require('./verify-reflected-pair-shard.cjs').pairShard(input,shard.start,shard.end)))throw Error('pair replay '+next);
     const expected=[];for(let i=next;i<shard.end;i++){let z=options[i];expected.push([i,false]);if(z.parts[0]===z.parts[1]&&z.sizes[0]===z.sizes[1])expected.push([i,true]);}
     if(!equal(shard.rows.map(r=>[r.index,r.exchange]),expected))throw Error('missing orientation');
     for(const r of shard.rows){const z=options[r.index];
       if(!equal([r.q,r.h],z.parts)||!equal([r.n,r.m],z.sizes)||z.budget!==r.b||r.near.withBoth||r.far.unresolved)throw Error('pair');
       if(r.far.largeLocalCannot+r.far.translationCannot+r.far.smLocalCannot+r.far.bothCrossCannot!==r.far.shapePairs)throw Error('far tally');
       total++;close+=r.near.disjoint;shapePairs+=r.far.shapePairs;withRot+=r.near.withRot;}
     next=shard.end;
   }
   if(next!==options.length)throw Error('incomplete pairs');
   const tri=require('./terminal-triples-'+K+'.json');
   if(tri.K!==K||!equal(tri.rows.map(x=>[x.parts,x.sizes,x.budget]),spec.combos.filter(z=>z.parts.length===3).map(x=>[x.parts,x.sizes,x.budget])))throw Error('triple coverage');
   for(const r of tri.rows){
     const [q,h]=r.parts,[n,m,l]=r.sizes,b=r.budget;
     if(r.kind==='distinct'){
       const t=r.result;if(n+b>=2*q||t.isolatedNearbySmallFits||t.shieldedBoth||t.both)throw Error('distinct triple');
       if(t.isolatedSmallFits&&(!r.deletion||r.deletion.ae.fixed||r.deletion.be.fixed||l+b>=Math.min(q,h)||n+m+b>=2*(q+h)))throw Error('distinct deletion');
     }else if(r.kind==='two-hexagons'){
       const t=r.result;if(n+b>=2*q||q<=m+b||t.smallPairFits||t.shieldedBoth||t.both)throw Error('two hexagons');
     }else if(r.kind==='repeated-small'){
       const f=r.fixed;if(n+b>=2*q||(f&&(f.pairFixed||f.isolatedSmallFits||f.isolatedNearbySmallFits||f.shieldedBoth||f.both))||r.swapped.some(t=>t.individualFits||t.farCompatible||t.both))throw Error('repeated small');
     }else if(r.kind==='repeated-large'){
       if(2*n+b>=4*q||r.records.some(t=>t.isolatedFits||t.both))throw Error('repeated large');
       if(r.records.some(t=>t.fixed)&&(!r.extra||r.extra.full.both||r.extra.full.shieldedBoth||r.extra.close.remotePass))throw Error('remote repeated large');
     }else throw Error('triple mode');
   }
   if(replay&&!equal(tri,require('./verify-reflected-triples-34-35.cjs').verifyTriples(input)))throw Error('triple replay');
   const quads=spec.combos.filter(z=>z.parts.length===4),four=require('./three-hexagon-component-exclusion.json');
   for(const z of quads){
     if(!equal(z.parts.slice(1),[6,6,6])||!equal(z.sizes.slice(1),[12,12,12]))throw Error('uncovered four-part type');
     const [q,n,b]=[z.parts[0],z.sizes[0],z.budget],r=four.find(x=>x.q===q&&x.n===n&&x.b===b);
     if(!r||r.fixedPair||r.embedsPair||r.embedsTriple||r.nearFixed||r.largeBoth||r.fourBoth)throw Error('four-part obstruction');
     if(replay&&!equal(r,require('./reflected-four-components.cjs').hexagons(q,n,b)))throw Error('four-part replay');
   }
   out.push({K,raw:raw.length,filtered:spec.combos.length,components:counts.slice(2),orientations:total,disjoint:close,farShapePairs:shapePairs,nearRotation:withRot,connectedRows:connected.rows});
 }
 return out;
}
if(require.main===module)console.log(JSON.stringify(verify(process.argv.includes('--replay'))));
module.exports={verify};
