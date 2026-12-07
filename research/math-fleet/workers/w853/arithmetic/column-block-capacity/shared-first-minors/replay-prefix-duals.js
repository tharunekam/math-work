"use strict";
const {pricePlane}=require("./prefix-dual");
const {countEnergies}=require("./energy-histogram");
const threshold=require("../../../research-notes/asymptotic/reflection-scale-panel.json");
function replay(data){
 const row=threshold.find(x=>x.n===data.n);
 if(!row||row.finalThreshold!==data.threshold||!Number.isSafeInteger(data.threshold))throw Error("reflection threshold");
 const bounds=data.planes.map(p=>{
   if(p.profile.length!==data.n||!p.rows.concat(p.columns).every(Number.isSafeInteger))throw Error("invalid plane");
   return pricePlane(p.profile,p.weights,p,data.threshold);
 });
 const prefixes=[],seen=new Set();let min=Infinity,max=-Infinity;
 for(const c of data.leaves){
   const p=c.prefix,k=p.join(",");
   if(p.length!==3||new Set(p).size!==3||p.some(d=>!Number.isInteger(d)||d<1||d>=data.n)||seen.has(k))throw Error("overlap");
   if(!Number.isInteger(c.plane)||!bounds[c.plane])throw Error("missing assignment bound");
   const value=bounds[c.plane](p);
   if(value<=0n||String(value)!==c.score)throw Error("invalid certificate");
   prefixes.push(p);seen.add(k);min=Math.min(min,Number(value));max=Math.max(max,Number(value));
 }
 let factorial=1n;for(let j=1;j<=data.n-4;j++)factorial*=BigInt(j);
 const h=countEnergies(data.n,data.threshold-2,prefixes);
 return {planes:data.planes.length,cylinders:prefixes.length,edgeInequalities:bounds.length*(data.n-1)**2,
   permutationsStrict:String(BigInt(prefixes.length)*factorial),lowEnergyStrict:h.total,leastScore:min,largestScore:max};
}
module.exports={replay};
if(require.main===module)console.log(JSON.stringify(replay(require("./order31-prefix-duals.json"))));
