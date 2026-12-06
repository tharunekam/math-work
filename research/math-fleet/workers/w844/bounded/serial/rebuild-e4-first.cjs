"use strict";
const fs=require("node:fs"),path=require("node:path");
const translate=function(s){
  const key=s.indexOf("namespace W844Interval4_1\n");if(key<0)throw Error("Missing signed first interval");
  const pre=s.slice(0,key);let masks=0;
  const p=pre.replace(/^theorem (PLm_eq|NLm_eq|RLm_eq|MLm_eq) : (.+) := by decide \+kernel$/gm,(_,name,t)=>{masks++;return `private noncomputable def checked_${name} : PLift (${t}) := ⟨by decide +kernel⟩\ntheorem ${name} : ${t} := checked_${name}.down`});
  let n=0;const q=s.slice(key).replace(/^theorem (m\d+) : (At .+) :=\n  ([^\n]+midAdvance [^\n]+(?:\n    \((?:he|hadd) := [^\n]+)*)$/gm,(_,name,t,term)=>{n++;return `private noncomputable def checked_${name} : PLift (${t}) :=\n  ⟨${term}⟩\ntheorem ${name} : ${t} := checked_${name}.down`});
  if(n!==30||masks!==4)throw Error(`Unexpected certificate structure, ${n} checkpoint and ${masks} mask declarations`);
  return {source:p+q,n,masks}
};
const file="OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.lean";
const source=fs.readFileSync(path.resolve(__dirname,"../../components-partitioned/proofs",file),"utf8");
const result=translate(source);
if(result.source!==fs.readFileSync(path.resolve(__dirname,"proofs",file),"utf8"))throw Error("E4 first-window terms differ");
console.log(JSON.stringify({checkpoints:result.n,mask_equalities:result.masks}));
