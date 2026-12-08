'use strict';
const {isolates}=require('../six-higher-model-nine-real-census.js'),{gcdZ}=require('../six-higher-model-nine-projection.js');
function traceSupports(shards,min,wildIds=[]){
 const inputs=new Map(),bins=new Map();
 for(const q of shards)for(const [j,ids]of q.records.entries()){if(ids===null)continue;
  for(const i of ids){const p=q.pool[i],k=p.join();if(!inputs.has(k))inputs.set(k,{p,ids:new Set()});inputs.get(k).ids.add(q.start+j);}}
 for(const a of inputs.values())for(const I of isolates(a.p.map(BigInt))){const k=I.join();if(!bins.has(k))bins.set(k,{I,values:[],ids:new Set(wildIds)});const z=bins.get(k);z.values.push(a.p);for(const id of a.ids)z.ids.add(id);}
 const out=new Map();let retained=0,near=0;
 for(const [box,z]of bins){if(z.ids.size<min)continue;retained++;
  let g=z.values[0].map(BigInt);for(let i=1;i<z.values.length&&g.length>1;i++)g=gcdZ(g,z.values[i].map(BigInt));
  const shared=g.length>1&&isolates(g).some(I=>I.join()===box),parts=shared?[g.map(String)]:z.values;if(!shared)near++;
  for(const p of parts){const k=p.join();if(!out.has(k))out.set(k,{poly:p,recordIds:new Set(),realBoxes:new Set()});const z2=out.get(k);z2.realBoxes.add(box);for(const id of z.ids)z2.recordIds.add(id);}
 }
 return {input:inputs.size,boxes:bins.size,retained,near,rows:[...out.values()].map(q=>({poly:q.poly,recordIds:[...q.recordIds].sort((a,b)=>a-b),realBoxes:[...q.realBoxes]}))};
}
module.exports={traceSupports};