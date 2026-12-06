import fs from 'node:fs';
import {contactEquations,testDiagram,recoverContactDiagram,disjointSlotCovers} from './wide-contact.mjs';

const [geometryFile,optionsFile,outFile]=process.argv.slice(2);
const geometries=JSON.parse(fs.readFileSync(geometryFile));
const {owners,rule_count}=JSON.parse(fs.readFileSync(optionsFile));
const available=[],rawOwners=[];
for(const [i,owner] of owners.entries()){
  const map=new Map();
  for(const [k,h] of owner.options){
    if(!map.has(k))map.set(k,[]);
    map.get(k).push(BigInt('0x'+h));available[k]=(available[k]??0n)|(1n<<BigInt(i));
  }
  rawOwners.push({raw:BigInt('0x'+owner.raw),labels:map});
}
const dict={availability:Array.from(available,v=>v??0n),allOwners:(1n<<BigInt(owners.length))-1n,owners:rawOwners};
const report={source:optionsFile,source_rule_count:rule_count,boards:owners.map(v=>v.first[0]),full_graphs:0,
 physical_sides:[224,504],all_slots:0,cover_possible:0,slot_queries:[],positive:[]};
for(const [rep,record] of geometries.entries()){
  const s=record[3],poses=record[4].map(v=>v.slice(1));const t=testDiagram(poses,s,504,dict);
  report.full_graphs++;report.all_slots+=t.allSlots;
  for(const i of t.cover){
    report.cover_possible++;
    const o=rawOwners[i],available=t.slots.map(slot=>slot.flatMap(k=>(o.labels.get(k)??[]).map(m=>[k,m])));
    const hits=disjointSlotCovers(o.raw,available,100000);
    const row=[rep,i,hits.nodes,hits.capped,hits.complete,hits.first];report.slot_queries.push(row);
    for(const choice of hits.first){
      const bySlot=[...choice].sort((a,b)=>a[0]-b[0]);
      const X=contactEquations(poses,s),Y=contactEquations(poses.map(([a,b,w,h])=>[b,a,h,w]),s);
      const cells=recoverContactDiagram(poses,s,504,bySlot.map(v=>v[1]),X,Y);
      if(cells)report.positive.push({rep,owner:i,cells,allocation:bySlot});
    }
  }
  if(rep%250===249)fs.writeFileSync(outFile,JSON.stringify(report)+'\n');
}
fs.writeFileSync(outFile,JSON.stringify(report)+'\n');console.log({graphs:report.full_graphs,available:report.all_slots,union:report.cover_possible,witnesses:report.positive.length,complete_allocations:report.slot_queries.reduce((a,v)=>a+v[4],0),capped:report.slot_queries.filter(v=>v[3]).length});
