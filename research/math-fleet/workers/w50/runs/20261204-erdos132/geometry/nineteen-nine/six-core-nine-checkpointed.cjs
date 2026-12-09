'use strict';
function combineParts(parts){
 if(parts.length!==7)throw Error('seven root-spoke ranges required');
 const sorted=parts.slice().sort((a,b)=>a.first-b.first),first=sorted[0],generic=new Set(),leaves={},nodes=Array(7).fill(0),finite=[];
 const identity=r=>JSON.stringify([r.word,r.q,r.order,r.base,r.automorphisms,r.hereditarySix,r.indexGeneration,r.maximumSpectrumDimension,r.allNineSixSubsetsChecked]);
 for(let i=0;i<7;i++){
  const part=sorted[i];
  if(part.first!==i||part.last!==i+1||identity(part)!==identity(first))throw Error('incompatible root-spoke ranges');
  for(let j=0;j<7;j++)nodes[j]+=part.nodes[j];
  for(const [name,count]of Object.entries(part.leaves))leaves[name]=(leaves[name]||0)+count;
  finite.push(...part.finite);for(const profile of part.generic)generic.add(profile);
 }
 return {...first,first:0,last:7,nodes,leaves,finite,generic:[...generic],strategy:'seven complete root-spoke ranges with certified modular row selection',ranges:sorted.map(p=>[p.first,p.last])};
}
module.exports={combineParts};
