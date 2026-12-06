import { readFileSync } from "node:fs";
const read = f => readFileSync(new URL(f, import.meta.url),"utf8");
function assemble(old, ranks, helper, i) {
  const head = "namespace W844MiddleSlice4_"+i+".FixedPlanes";
  const tail = "end W844MiddleSlice4_"+i+".FixedPlanes";
  const begin = old.indexOf(head), end = old.indexOf(tail, begin);
  if (begin < 0 || end < begin) throw Error("Missing fixed-plane source");
  const single = (s, before, after) => {
    if (s.split(before).length !== 2) throw Error("Missing or repeated template: "+before);
    return s.replace(before, after);
  };
  const mod = ranks.replace(/^import Mathlib\n/,"").replace(/\n#print axioms[^\n]+/g,"").trim();
  let code = old.slice(begin,end);
  code = single(code, "/-- Combine the two sign masks", helper+"/-- Combine the two sign masks");
  code = single(code, "def piece (mask positive", "def piece (p mask positive");
  code = single(code, "fastCut negative a u", "operandCut p negative a u");
  code = single(code, "theorem piece_eq (mask positive", "theorem piece_eq (p mask positive");
  code = single(code, "    piece mask positive", "    piece p mask positive");
  code = single(code, "simp only [fastCut_eq]", "simp only [fastCut_eq, operandCut_eq]");
  code = single(code, "        piece mask row.positive", "        piece row.prime mask row.positive");
  return old.slice(0,begin)+mod+"\n\n"+code+old.slice(end);
}
const id="OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H";
for (const i of [1,2]) {
  const file=id+i+".lean";
  const actual=assemble(read("../prime-operands/proofs/"+file),read("OperandRanks.lean"),read("operand-cut.lean.inc"),i);
  if (actual!==read("proofs/"+file)) throw Error("Candidate mismatch for "+file);
  console.log(file,Buffer.byteLength(actual,"utf8"));
}
