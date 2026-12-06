"use strict";

function assemble(prepared, core, shared, suffix, index, endpoint) {
  const marker="\nsection\nnamespace W844Interval4_1\n";
  const begin=prepared.indexOf(marker);
  if (begin<0 || prepared.indexOf(marker,begin+1)!==-1) throw Error("Missing unique first-window checkpoint section");
  const examples=core.indexOf("example : count 1");
  if (examples<0) throw Error("Missing public packed population count theorem");
  const clean=s=>s.split("\n").filter(l=>!l.startsWith("import ")&&!l.startsWith("#print axioms ")).join("\n").trim();
  const modules=[core.slice(0,examples)+"end W844.PackedCount\n",shared,suffix,index,
    endpoint.replaceAll("W844MiddlePartitions4","W844MiddleSlice4_1")];
  const old="W844MiddleSlice4_1.Prepared.run_eq",tail=prepared.slice(begin);
  if(tail.split(old).length!==31) throw Error("Expected exactly thirty signed arithmetic checks");
  return prepared.slice(0,begin)+"\n"+modules.map(s=>"section\n"+clean(s)+"\nend\n").join("\n")+
    tail.replaceAll(old,"W844MiddleSlice4_1.Indexed.run_eq");
}

if(require.main===module){
  const fs=require("node:fs"),path=require("node:path");
  const read=p=>fs.readFileSync(path.resolve(__dirname,p),"utf8");
  const stem="OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1";
  const name=stem+".H1.lean";
  const {assemblePrepared}=require("../../stock/assemble_e4h3.cjs");
  const pre=assemblePrepared(read("../../reductions/"+stem+".lean"),
    read("../../../../components-partitioned/proofs/"+name),read("../../prepared/Prepared4.lean"),1);
  const result=assemble(pre.source,read("../PackedCount.lean"),read("../Shared.lean"),read("../RankWord.lean"),
    read("../RankIndex.lean"),read("../Indexed4.lean"));
  if(result!==read(name))throw Error("Indexed first-window source differs");
  console.log(JSON.stringify({bytes:Buffer.byteLength(result),checkpoints:pre.count}));
}
