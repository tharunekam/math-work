'use strict';
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function verifyTriplesArchive(input,tri){
 const K=input.spec.K,options=input.spec.combos.filter(x=>x.parts.length===3),counts={},remaining=new Set();
 if(tri.K!==K||!same(options.map(r=>[r.parts,r.sizes,r.budget]),tri.rows.map(r=>[r.parts,r.sizes,r.budget])))throw Error('triple coverage');
 function check(x,why){if(!x)throw Error(why);}
 for(const r of tri.rows){
  const [q,h,j]=r.parts,[n,m,l]=r.sizes,b=r.budget;
  check(q+h+j===K&&n+m+l+b===2*K-1,'triple budget');
  counts[r.kind]=(counts[r.kind]||0)+1;
  if(r.kind==='distinct'){
   const z=r.result;check(n+b<2*q&&!z.shieldedBoth&&!z.both,'distinct cluster');
   if(!z.isolatedSmallFits&&!z.isolatedNearbySmallFits)continue;
   const d=r.deletion;check(d&&d.remaining===q+h&&l+b<Math.min(q,h)&&n+m+b<2*(q+h),'small-component deletion');
   remaining.add(q+h);
   if(d.ae.fixed||d.be.fixed){
    check(m+b<2*h&&d.nearA&&d.nearB,'remote capacity');
    for(const [near,c] of [[d.nearA,d.ae],[d.nearB,d.be]])check(near.disjoint===c.placesChecked&&near.fixed===c.fixed&&Array.isArray(near.unresolved)&&!near.unresolved.length,'remote attachment');
   }
  }else if(r.kind==='two-hexagons'){
   const z=r.result;check(h===6&&j===6&&m===12&&l===12&&n+b<2*q&&q>m+b&&!z.smallPairFits&&!z.shieldedBoth&&!z.both,'hexagon pair');
  }else if(r.kind==='repeated-small'){
   check(q>h&&h===j&&m===l&&n+b<2*q,'repeated-small type');
   const z=r.fixed;check(!z||(!z.isolatedSmallFits&&!z.isolatedNearbySmallFits&&!z.shieldedBoth&&!z.both),'fixed small members');
   check(r.swapped.every(t=>!t.individualFits&&!t.farCompatible&&!t.both),'exchanged small members');
  }else if(r.kind==='repeated-large'){
   check(q===h&&n===m&&j<q&&2*n+b<4*q&&r.remaining===2*q,'repeated-large type');
   check(r.records.every(t=>!t.isolatedFits&&!t.both),'exchanged large members');remaining.add(2*q);
   if(r.records.some(t=>t.fixed))check(r.extra&&!r.extra.full.shieldedBoth&&!r.extra.full.both&&!r.extra.close.remotePass,'fixed large attachment');
  }else throw Error('triple type');
 }
 return {K,rows:tri.rows.length,counts,smallerPairs:[...remaining].sort((a,b)=>a-b)};
}
function verify(K,replay=false){
 const input=require(K===36?'./reflected-disconnected-inventory-36.json':'./reflected-inventory-'+K+'.json'),tri=require('./terminal-triples-'+K+'.json');
 if(replay&&!same(tri,require('./verify-reflected-triples-36-37.cjs').verifyTriples(input)))throw Error('matrix replay');
 return verifyTriplesArchive(input,tri);
}
if(require.main===module)console.log(JSON.stringify([36,37].map(K=>verify(K,process.argv.includes('--replay')))));
module.exports={verify,verifyTriplesArchive};
