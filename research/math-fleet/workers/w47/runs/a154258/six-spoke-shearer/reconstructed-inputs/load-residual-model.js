"use strict";
const {mixedModel}=require("./load-mixed-model.js");
function addResidualInputs(pack,source,receipts,crt){
 const joint=crt.census.primitive_cap;
 if(joint!==crt.audit.primitive_cap)throw Error("unverified joint cap");
 const R=pack.data.R["13,17,29"];R[0]=Math.min(R[0],joint);
 const byKey=new Map(receipts.map(z=>[[z.phase,z.free].join(),z]));
 if(byKey.size!==4||receipts.length!==4)throw Error("four phase partitions");
 const certs=Object.fromEntries([0,1].map(phase=>{
  const rows=[23,31].map(free=>byKey.get([phase,free].join()));
  for(const a of rows)if(a.modulus!==source.residual||a.classes!==713/a.free||a.cap!==Math.max(...a.class_caps)||a.class_caps.length!==a.classes||
      a.class_caps.some((v,i)=>v!==a.tests.filter(z=>z.c===i).reduce((acc,r)=>acc+r.clique,0)))throw Error("partition census");
  return [phase,[1,rows[0].cap,rows[1].cap,Math.min(...rows.map(a=>a.class_caps.reduce((x,y)=>x+y,0)))]];
 }));
 if(JSON.stringify(source.phase_transfers.map(x=>x.j))!==JSON.stringify([0,1,2,3,4,5]))throw Error("phase indices");
 pack.data.mode3ResidualFiberCaps={"23,31":source.phase_transfers.map(t=>certs[t.base])};
 return pack;
}
function residualModel(read,certificate="1119-synchronized-seven-fields.json"){
 const receipts=[0,1].flatMap(j=>[23,31].map(q=>read("composite-2139-fibers-j"+j+"-free"+q+".json")));
 return addResidualInputs(mixedModel(read),read("composite-2139-source.json"),receipts,read(certificate));
}
module.exports={residualModel,addResidualInputs};
