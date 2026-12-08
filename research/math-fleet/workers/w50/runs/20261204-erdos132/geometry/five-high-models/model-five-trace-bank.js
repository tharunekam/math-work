'use strict';
const {allResZ,physicalCosine}=require('../six-higher-model-one-step-projection.js');
const {traceSupports}=require('./trace-supports.js');
function fiveTraceBank(broad,wild){
 const shaders=broad.map(s=>({...s,pool:s.pool.slice(),records:s.records.slice()}));
 for(const w of wild.words){const q=shaders.find(s=>w.id>=s.start&&w.id<s.start+s.count);if(q.records[w.id-q.start]!==null)throw Error('wrong wild index');
  q.records[w.id-q.start]=w.supports.map(p=>q.pool.push(p)-1);
 }
 const curves=wild.groups.map(g=>g.p.map(p=>p.map(BigInt)));if(wild.groups.some(g=>g.ids.length>2))throw Error('two-observer component bound');
 const crossings=new Map();
 for(let i=0;i<curves.length;i++)for(let j=0;j<i;j++){
  const res=allResZ(curves[i],curves[j]);if(!res.length)throw Error('two retained curves share a component');
  const p=physicalCosine(res,[1,2,4]);if(p.length>1)crossings.set(p.join(),p.map(String));
 }
 const seed=[...crossings.values()],ids=seed.map((_,i)=>i);
 shaders.push({model:5,start:960,count:2,pool:seed,records:[ids,ids]});
 const traces=traceSupports(shaders,2),wildIds=wild.words.map(w=>w.id);
 for(const r of traces.rows)r.recordIds=[...new Set([...wildIds,...r.recordIds.filter(v=>v<960)])].sort((a,b)=>a-b);
 return {...traces,curveCrossings:crossings.size};
}
module.exports={fiveTraceBank};