"use strict";
const {residualModel}=require("./load-residual-model.js");
function torusModelFrom(base,screen,first,second,crt){
 if(screen.multiplier!==2048||screen.groups.length!==Object.keys(base.data.R).length)throw Error("support screen schema");
 base.data.torusScreens=Object.fromEntries(screen.groups.map(g=>[g.support.join(","),g]));
 for(const [k,g] of Object.entries(base.data.torusScreens)){
  if(!(k in base.data.R)||g.modes.length!==2||g.modes.some((m,i)=>m.mode!==[1,3][i]||m.lower!==screen.multiplier*m.mode*g.support.reduce((a,b)=>a*b,1)))throw Error("support registration");
 }
 if(first.bounds.level!=="partial"||second.bounds.level!=="blocks45"||crt.census.primitive_cap!==crt.audit.primitive_cap)throw Error("certificates mismatch");
 base.data.R["13,17,29"][0]=Math.min(base.data.R["13,17,29"][0],crt.census.primitive_cap);
 const partial=first.bounds.phases,whole=second.bounds.phases;
 base.data.mode3ResidualFiberCaps["23,31"]=[0,1,1,0,1,1].map(p=>[1,...partial[p].one_free,Math.min(partial[p].full,whole[p].full)]);
 return base;
}
function torusModel(read){return torusModelFrom(residualModel(read),read("torus-small-event-primes.json"),read("composite-2139-stage-partial.json"),read("composite-2139-stage-blocks45.json"),read("1119-joint-428400.json"));}
module.exports={torusModel,torusModelFrom};
