"use strict";

const fs = require("node:fs");

function addSieve(s,core,bridge){
 // The original credit and all original imports stay at the front of the file.
 const i=s.indexOf("namespace MathFleet.",s.indexOf("import Mathlib"));
 if(i<0)throw Error("missing source namespace");
 const lastDoc=s.lastIndexOf("/-",i);
 const where=lastDoc>=0&&s.indexOf("-/",lastDoc)<i?lastDoc:i;
 s=s.slice(0,where)+core+"\n"+bridge+"\n"+s.slice(where);
 const replace=(a,b)=>{if(s.split(a).length!==2)throw Error("expected one source anchor");s=s.replace(a,b);};
 replace("    (checkCongRec lo hi xs 1)\n","    (cond (MathFleet.W406.Congruence256.avoids xs) true (checkCongRec lo hi xs 1))\n");
 replace("        have hres := checkCongRec_sound hgt le_rfl hcong (Finset.mem_powerset.mp hU)\n        simp only [one_mul] at hres\n        exact hres hlo hhi hm hq","        cases sieve : MathFleet.W406.Congruence256.avoids xs with\n        | true => exact (MathFleet.W406.Congruence256.finite_sound hn sieve (Finset.mem_powerset.mp hU)) hm\n        | false =>\n          have passed : checkCongRec (min (b+1) z) (max (z-1) H) xs 1 = true := by\n            simpa only [sieve,cond_false] using hcong\n          have hres := checkCongRec_sound hgt le_rfl passed (Finset.mem_powerset.mp hU)\n          simp only [one_mul] at hres\n          exact hres hlo hhi hm hq");
 return s;
}

const [original, corePath, bridgePath, out] = process.argv.slice(2);
if (!out) throw Error("usage: node assemble.cjs original.lean Congruence256.lean FiniteCongruence.lean output.lean");
const read = path => fs.readFileSync(path, "utf8");
const embedded = source => source.replace(/^(?:import [^\n]+\n)+\s*/, "").replace(/\n#print axioms[^\n]*\s*$/, "");
const result = addSieve(read(original),embedded(read(corePath)),embedded(read(bridgePath))).trimEnd()+"\n";
fs.writeFileSync(out, result);
