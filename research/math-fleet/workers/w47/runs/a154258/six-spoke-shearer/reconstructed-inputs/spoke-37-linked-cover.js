"use strict";
function linked37(rows,profiles,pure){
const P=[7,11,13,17,19,23,29,31],u=pure.small_towers.find(z=>z.q===37),scale=BigInt(pure.scale),den=1369n*scale,results=[];
for(let m=0;m<256;m++){const keys=[1,...P.filter((_,i)=>m&1<<i)],phases=[];
 for(let h=0;h<2;h++)for(let j=0;j<6;j++){let cost=0;
  for(const core of keys)for(const r of rows.filter(z=>z.core===core)){let known=0;
   for(const [p] of r.found){const hit=profiles.find(z=>z.core===core&&z.mode===r.mode&&z.prime===String(p));if(!hit)throw Error("missing fiber");known+=hit.phase_maxima[h][j];}
   cost+=known+37*r.unexamined_cap;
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
module.exports={linked37};
if(require.main===module){
const fs=require("node:fs"),path=require("node:path"),read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")),P=[7,11,13,17,19,23,29,31],
 z=require("./spoke-37-order-screen.js").pairOrderCensus(P,37,10000000),want=read("spoke-37-order-ceilings-10m.json");
 if(JSON.stringify(z)!==JSON.stringify(want))throw Error("order products");
 const profiles=[];for(const core of [1,...P]){const data=z.filter(r=>r.core===core).flatMap(r=>r.found.map(([p])=>require("./spoke-37-conditional-fibers.js").conditionalLocal(p,r.mode,core,37)));if(JSON.stringify(data)!==JSON.stringify(read("spoke-37-fibers-core-"+core+".json")))throw Error("conditional counts");profiles.push(...data);}
 const x=linked37(z,profiles,read("../../weighted-cover/consecutive-periods/prime-power-towers.json")),c={denominator:x.denominator,certified_first_layer_subsets:x.certified_first_layer_subsets,certified_full_pure_tower_subsets:x.certified_full_pure_tower_subsets,maximal_first_layer:x.maximal_first_layer,maximal_pure_tower:x.maximal_pure_tower,certified:x.results.filter(r=>r.first_layer_minimum>0)};if(JSON.stringify(c)!==JSON.stringify(read("spoke-37-linked-cover.json")))throw Error("conditional budgets");console.log(c.maximal_pure_tower);}
