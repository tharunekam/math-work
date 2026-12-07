"use strict";
const fs=require("node:fs");
function fastClashCandidate(source,lean){const before="private def scalarClash (s : Nat × Nat) : Bool :=\n  (diffuse 8 (Nat.land (Nat.land s.1 s.2) (low 218))).testBit 0\n\n",proof="    ClosedState 218 s := by\n  intro c _ fr fb\n  change Bit (diffuse 8 ";for(const t of [before,proof])if(source.split(t).length!==2)throw Error("The source no longer has the original scalar clash interface");return source.replace(before,lean).replace(proof,"    ClosedState 218 s := by\n  rw [scalarClash_eq] at h\n  intro c _ fr fb\n  change Bit (diffuse 8 ");}
if(require.main===module){const [input,lemma,output]=process.argv.slice(2);if(!output)throw Error("Expected input, lemma source, output");const s=fastClashCandidate(fs.readFileSync(input,"utf8"),fs.readFileSync(lemma,"utf8"));if(Buffer.byteLength(s)>524288)throw Error("Source exceeds official size bound");fs.writeFileSync(output,s);}
module.exports=fastClashCandidate;
