import {readFileSync,writeFileSync} from "node:fs";
const build = (s,part,rows,step)=>{
 const ns="W844Interval4_"+part, qual="W844MiddleSlice4_"+part+".W844Large4";
 const old=s.indexOf("namespace "+ns+"\n"),b=s.indexOf("\n\n",s.indexOf("theorem initialState",old)),e=s.indexOf("\nend "+ns,b);if(old<0||b<old||e<b)throw Error("Source shape");
 let maskCount=0;const start=s.slice(0,b).replace(/^theorem (PLm_eq|NLm_eq|RLm_eq|MLm_eq) : (.+) := by decide \+kernel$/gm,(_,n,t)=>{maskCount++;return `private noncomputable def sealed_${n} : PLift (${t}) := ⟨by decide +kernel⟩\ntheorem ${n} : ${t} := sealed_${n}.down`});if(maskCount!==4)throw Error("maskCount "+maskCount);
 let block=`\n\nprivate theorem advanceBlock {A : ℕ} {total delta next : ℤ}\n    (prev : At A total) (value : ${qual}.runL ${step} 1 A = delta)\n    (sum : total + delta = next) : At (A+${step}) next :=\n  ${qual}.midAdvance (A := A) ${step} 1 delta prev (he := value) (hadd := by omega)\n\n`;
 let cum=0,prior=rows[0][0],prev="initialState";for(const [a,delta] of rows){if(a!==prior)throw Error("noncontiguous");let end=a+step,next=cum+delta;block+=`set_option maxRecDepth 200000 in\nset_option maxHeartbeats 4000000 in\nprivate noncomputable def cert${end} : PLift (At ${end} (${next})) :=\n  ⟨advanceBlock (A := ${a}) (total := (${cum})) (delta := (${delta})) ${prev} (by decide +kernel) (by decide)⟩\n\n`;cum=next;prior=end;prev=`cert${end}.down`;}
 block+=`theorem m${prior} : At ${prior} (${cum}) := ${prev}\n`;
 return start+block+s.slice(e);
};
const data=JSON.parse(readFileSync(new URL("./blocks.json",import.meta.url),"utf8"));
for(const [part,rows] of [[1,data.first],[2,data.second]]){
  const file="OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H"+part+".lean";
  const prior=readFileSync(new URL("../../components-partitioned/proofs/"+file,import.meta.url),"utf8");
  const generated=build(prior,part,rows,data.width),target=new URL("./proofs/"+file,import.meta.url);
  if(process.argv.includes("--write"))writeFileSync(target,generated);
  else if(readFileSync(target,"utf8")!==generated)throw Error("Source drift: "+file);
}
