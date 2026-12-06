#!/usr/bin/env node
"use strict";

// node generate_local_rup.cjs D INSTANCE.cnf TRIMMED.json NoTwoDisjointCertificate.lean > Generated.lean
// TRIMMED is a list of {id,clause,hints} using one-based DIMACS identifiers and signed literals.
const fs = require("node:fs");
function modularRup(n,dimacs,proof,old) {
const input=dimacs.trim().split(/\r?\n/).filter(s=>s&&s[0]!=="p"&&s[0]!=="c").map(s=>s.trim().split(/\s+/).map(Number).slice(0,-1)), count=input.length, all=new Map(input.map((s,i)=>[i+1,s])), used=new Set();
function lit(c){return "["+c.map(k=>"("+String(Math.abs(k)-1)+", "+(k>0?"true":"false")+")").join(", ")+"]"}
for(const a of proof){const stack=new Set(a.clause.map(x=>-x));let conflict=false;for(const hint of a.hints){const c=all.get(hint);if(!c)throw Error("forward or missing input "+hint);if(hint<=count)used.add(hint);const rs=c.filter(k=>!stack.has(-k));if(rs.length===0){conflict=true;break}if(rs.length!==1)throw Error("not a unit at "+a.id);stack.add(rs[0]);}if(!conflict)throw Error("unproved clause "+a.id);all.set(a.id,a.clause)}
if(proof.at(-1).clause.length!==0)throw Error("missing empty result");
const chosen=n===4?20:60, target="cnf "+n+" [0, "+chosen+"]", lines=["import NoTwoIncidenceCNF","import LocalRup","","/-! A kernel-checkable normalized Q"+n+" incidence certificate. Each learned","clause reduces only its own stated reasons. Earlier proof terms are opaque.","The original DIMACS clauses are related once to the geometric encoding. -/","namespace MathFleet.W58.NoTwoIncidenceQ"+n,"open Std.Sat", "open NoTwoIncidenceCNF LocalRup", "", "set_option maxRecDepth 32768", "set_option maxHeartbeats 0", ""];
for(const [k,v]of all)if(k>count||used.has(k))lines.push("private def c"+k+" : Cl := "+lit(v));
let rendered=input.map((c,i)=>used.has(i+1)?"c"+(i+1):lit(c));
lines.push("","private def base : Array Cl := #[");
for(let i=0;i<rendered.length;i+=8)lines.push("  "+rendered.slice(i,i+8).join(", ")+(i+8<rendered.length?",":"]"));
lines.push("","private theorem source_eq : ("+target+").clauses = base := by decide +kernel","","private def Input (v : Nat → Bool) : Prop := ∀ c ∈ base, Holds v c","","private theorem original {v : Nat → Bool} (hv : ("+target+").eval v = true) : Input v := by","  intro c hc","  apply LocalRup.holds_of_cnf hv","  rwa [source_eq]","");
for(const k of [...used].sort((x,y)=>x-y))lines.push("private theorem m"+k+" : c"+k+" ∈ base := by decide +kernel");
for(const {id,clause,hints} of proof){const names=hints.map(k=>"c"+k);const terms=hints.map(k=>k<=count?"h c"+k+" m"+k:"l"+k+" v h");lines.push("","private theorem l"+id+" (v : Nat → Bool) (h : Input v) : Holds v c"+id+" :=", "  LocalRup.entails v c"+id+" ["+names.join(", ")+"] (by decide +kernel)","    ⟨"+[...terms,"trivial"].join(", ")+"⟩");}
const e=proof.at(-1).id;lines.push("","theorem q"+n+"_unsat : ("+target+").Unsat := by","  intro v","  apply eq_false_of_ne_true","  intro hv","  have h : Holds v [] := l"+e+" v (original hv)","  obtain ⟨l, hl, _⟩ := h","  exact List.not_mem_nil hl","");
const oldlines=old.split("\n");for(const ln of oldlines)if(ln.startsWith("theorem q"+n+"_layout :")||ln.startsWith("theorem q"+n+"_geometry :")||ln.startsWith("theorem q"+n+"_first_face :")||ln.startsWith("theorem q"+n+"_second_face :"))lines.push(ln);
for(const start of ["theorem q"+n+"_geometric_exclusion ","theorem normalized_q"+n+" "]){let j=oldlines.findIndex(l=>l.startsWith(start));lines.push("");while(j<oldlines.length&&oldlines[j]!=="")lines.push(oldlines[j++]);}
lines.push("","#print axioms q"+n+"_unsat","#print axioms q"+n+"_geometric_exclusion","#print axioms normalized_q"+n,"","end MathFleet.W58.NoTwoIncidenceQ"+n,"");return {source:lines.join("\n"),clauses:count,used:used.size,actions:proof.length,reason_uses:proof.reduce((s,p)=>s+p.hints.length,0)};
}

if (require.main === module) {
  const [, , dim, cnfFile, proofFile, templateFile] = process.argv;
  if (!templateFile || !["4","5"].includes(dim)) {
    throw Error("expected DIMENSION DIMACS TRIMMED_JSON STATEMENT_TEMPLATE");
  }
  const read = p => fs.readFileSync(p, "utf8");
  const result = modularRup(Number(dim), read(cnfFile), JSON.parse(read(proofFile)), read(templateFile));
  process.stdout.write(result.source);
}
