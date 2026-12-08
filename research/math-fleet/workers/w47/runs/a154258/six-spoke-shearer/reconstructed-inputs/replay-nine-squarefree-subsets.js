"use strict";
const fs=require("node:fs"),path=require("node:path");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const equal=(a,b,k)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(k);};
const {exactSplit}=require("./torus-split-screen.js");
const {conditionalLocal}=require("./spoke-37-conditional-fibers.js");
const {analyzeResidual}=require("./composite-spoke-37-profile.js");
const {makeNine}=require("./nine-support-geometry.js");
const {extendedCensus}=require("./nine-matching-census.js");
const P=[7,11,13,17,19,23,29,31,37];
for(let i=0;i<8;i++)for(const g of read("nine-mixed-characteristics-"+i+".json")){
 for(const m of g.modes)for(const reverse of [false,true])
  equal(exactSplit(g.s,m.mode,m.multiplier,reverse),m.hits,"exact split trace");
}
for(const core of P.slice(0,-1)){
 for(const v of read("full-core-37-extracted-"+core+".json"))
  equal(conditionalLocal(Number(v.prime),v.mode,1,37*core),v,"full extracted fiber");
 for(const mode of [1,3])if(core===7||((core===11||core===13)&&mode===1)){
  const v=read("full-core-37-fibers-"+core+"-"+mode+".json");
  equal(analyzeResidual(BigInt(v.initial),1,mode,37*core),v,"residual discriminant");
 }
}
const z=makeNine(read);equal(z.audit,read("nine-squarefree-support-bounds.json"),"all upper counts");
const rows=extendedCensus(P,z.width,z.regions),passed=rows.filter(r=>BigInt(r.minimum_proper_side_margin.num)>0n&&BigInt(r.matching_bound)>0n);
const failed=rows.filter(r=>!passed.includes(r)).map(r=>({U:r.U,p:r.p,matching_bound:r.matching_bound,proper_union_margin:r.minimum_proper_side_margin}));
equal({coordinate_set:P,new_supports:z.audit.length,shapes:Object.keys(z.regions).length,passing:passed,unsuccessful:failed},read("nine-squarefree-certified-subsets.json"),"exact matching census");
if(passed.filter(x=>x.U.length===7).length!==56||passed.filter(x=>x.U.length===8).length!==7)throw Error("scope mismatch");
console.log("56 new seven-coordinate and seven new eight-coordinate tuple-parity cases");
