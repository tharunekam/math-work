"use strict";
const {logBounds}=require("./tangent");
function naturalCut(placed,occupancy){
 const n=placed.length,c=[0n,...occupancy.occupancyNumerators.map(BigInt)];
 if(occupancy.n!==n||c.length!==n||c.reduce((a,b)=>a+b)!==BigInt(n)*BigInt(occupancy.naturalPermanent))throw Error("occupancy");
 const free=[],values=new Set(placed.filter(Boolean)),labels=[];
 for(let i=1;i<n;i++){if(!placed[i])free.push(i);if(!values.has(i))labels.push(i);}
 free.sort((a,b)=>c[a]>c[b]?-1:c[a]<c[b]?1:a-b);
 const f=placed.slice();free.forEach((d,i)=>{f[d]=labels[i];});
 if(f.every((v,i)=>v===i)){
   if(free.some((d,i)=>i>0&&c[free[i-1]]===c[d]))return null;
   return "identity minimum";
 }
 let lower=0n;for(let d=1;d<n;d++)if(d!==f[d])lower+=c[d]*logBounds(BigInt(f[d]),BigInt(d))[0];
 return lower>0n?"strict":null;
}
module.exports={naturalCut};
