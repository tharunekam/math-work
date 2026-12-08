"use strict";
function refinedLinked37(rows,profiles,pure,units){
const P=[7,11,13,17,19,23,29,31],u=pure.small_towers.find(z=>z.q===37),scale=BigInt(pure.scale),den=1369n*scale,results=[];
for(let m=0;m<256;m++){const keys=[1,...P.filter((_,i)=>m&1<<i)],phases=[];
 for(let h=0;h<2;h++)for(let j=0;j<6;j++){let cost=0;
  for(const core of keys)for(const r of rows.filter(z=>z.core===core)){let known=0;
   for(const [p] of r.found){const hit=profiles.find(z=>z.core===core&&z.mode===r.mode&&z.prime===String(p));if(!hit)throw Error("missing fiber");known+=hit.phase_maxima[h][j];}
   const u=units.find(z=>z.core===core&&z.mode===r.mode);if(r.unexamined_cap&&!u)throw Error('incomplete residual profile');if(u&&(u.initial!==r.residual||u.splits.length||u.leaves.length!==1||u.leaves[0].modulus!==r.residual||u.leaves[0].certificate.gcd!=='1'))throw Error('residual registration');cost+=known+(u?r.unexamined_cap*u.leaves[0].profile.phase_maxima[h][j]:0);
  }
  let remaining=null;
  if(j%2===0){const cell=3*(h+1)+(j/2)%3;
   const hi=BigInt(u.upper_nine[cell])-BigInt(u.layers[0].upper_units[cell]);
   remaining=String(BigInt(1369-cost)*scale-1369n*hi);}
  phases.push({h,j,forbidden_upper:cost,survivors:1369-cost,including_pure_tower_numerator:remaining});
 }
 const first=phases.reduce((a,b)=>Math.min(a,b.survivors),1369);
 const ext=phases.filter(v=>v.including_pure_tower_numerator!==null).map(v=>BigInt(v.including_pure_tower_numerator)).reduce((a,b)=>a<b?a:b);
 results.push({mask:m,links:keys.slice(1),first_layer_minimum:first,pure_tower_minimum_num:String(ext),phases});
}
const f=results.filter(x=>x.first_layer_minimum>0),e=results.filter(x=>BigInt(x.pure_tower_minimum_num)>0n);
const maximal=a=>a.filter(x=>!a.some(y=>x.mask!==y.mask&&(x.mask&y.mask)===x.mask)).map(x=>x.links);
return {denominator:String(den),certified_first_layer_subsets:f.length,certified_full_pure_tower_subsets:e.length,
 maximal_first_layer:maximal(f),maximal_pure_tower:maximal(e),results};
}
function replay(root){
 const fs=require("node:fs"),path=require("node:path"),read=f=>JSON.parse(fs.readFileSync(path.join(root,f),"utf8"));
 const P=[7,11,13,17,19,23,29,31],orders=require("./spoke-37-order-screen.js").pairOrderCensus(P,37,10000000),profiles=[],units=[];
 const equal=(a,b,k)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(k);};
 equal(orders,read("spoke-37-order-ceilings-10m.json"),"primitive orders");
 const fiber=require("./spoke-37-conditional-fibers.js").conditionalLocal,stage=require("./stride-product-screen.js").screenProgression,
  analyze=require("./composite-spoke-37-profile.js").analyzeResidual,newProfiles=[];
 for(const c of [1,...P]){
  const baseProfiles=[];for(const row of orders.filter(v=>v.core===c)){
   for(const [p] of row.found)baseProfiles.push(fiber(p,row.mode,c,37));
   if(c===1)continue;
   let current=row;
   for(const K of [16384,65536]){const result=stage(current,K);equal(result,read("spoke-37-stride-"+K+"-core-"+c+".json").find(x=>x.mode===row.mode),"stride screen");
    for(const [p] of result.hits)newProfiles.push(fiber(p,row.mode,c,37));
    row.found.push(...result.hits);current=result;
   }
   row.residual=current.residual;row.unexamined_cap=current.cap;
   const unit=analyze(BigInt(current.residual),c,row.mode,37);equal(unit,read("spoke-37-unit-profiles-"+c+"-"+row.mode+".json"),"all finite-ring differences");units.push(unit);
  }
  equal(baseProfiles,read("spoke-37-fibers-core-"+c+".json"),"extracted prime fibers");profiles.push(...baseProfiles);
 }
 equal(newProfiles,read("spoke-37-stride-extracted-fibers.json"),"extra actual profiles");profiles.push(...newProfiles);
 const pure=read("../../weighted-cover/consecutive-periods/prime-power-towers.json"),res=refinedLinked37(orders,profiles,pure,units);
 const evidence={stage:65536,supports:18,known:profiles.length,unresolved_factor_cap:orders.reduce((s,r)=>s+r.unexamined_cap,0),unit_classes:units.reduce((s,z)=>s+z.leaves[0].certificate.classes,0),residual_indexed_pairs:units.reduce((s,z)=>s+z.leaves[0].profile.ordered_pairs,0),all_subsets_certified:res.certified_full_pure_tower_subsets,denominator:res.denominator,all_links:res.results[res.results.length-1]};
 equal(evidence,read("all-eight-links-to-37.json"),"registered nine-coordinate outcome");
 // Accumulate maxima directly per prime or residual packet. This order never iterates link subsets.
 for(const z of evidence.all_links.phases){
  const known=profiles.reduce((a,x)=>a+x.phase_maxima[z.h][z.j],0);
  const rest=units.reduce((a,x)=>a+orders.find(v=>v.core===x.core&&v.mode===x.mode).unexamined_cap*x.leaves[0].profile.phase_maxima[z.h][z.j],0);
  if(known+rest!==z.forbidden_upper||1369-known-rest!==z.survivors)throw Error("independent charge");
 }
 console.log(JSON.stringify(evidence));
}
module.exports={refinedLinked37,replay};
if(require.main===module)replay(__dirname);
