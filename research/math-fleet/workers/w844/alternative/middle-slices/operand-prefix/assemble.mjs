import { readFileSync, writeFileSync } from "node:fs";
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
  // The two windows share the same previously checked operand-rank and mask identities.
  code = single(code, `    simp only [planeSum, H2Pop.classSum, ih, H2Pop.classPart,
      Nat.shiftRight_and_distrib, shift_cancel]`, `    change planeSum z (H2Seg.periodic g depth) n + ((z >>> n) &&& H2Seg.periodic g depth) =
      H2Pop.classSum z g depth n + ((z &&& (H2Seg.periodic g depth <<< n)) >>> n)
    rw [ih, Nat.shiftRight_and_distrib, shift_cancel]`);
  code = single(code, `  unfold planeChunk chunkExact
  rw [planePop_eq (Nat.mod_lt mask (Nat.two_pow_pos width))]`, `  unfold planeChunk chunkExact
  exact congrArg (fun v : ℕ => Bool.rec (motive := fun _ => Nat) v 0 (Nat.beq width 0))
    (planePop_eq (Nat.mod_lt mask (Nat.two_pow_pos width)))`);
  code = single(code, `  unfold fastCut cutCountE
  split`, `  change (if ((B >>> a) % 2^(b-a)) = 0 ∧ b-a ≤ 524286 then 0
      else planePop ((B >>> a) % 2^(b-a)) (b-a)) =
    H1P2E.ecnt ((B >>> a) % 2^(b-a)) (b-a)
  split`);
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
  if (process.argv.includes("--write")) writeFileSync(new URL("proofs/"+file,import.meta.url),actual);
  if (actual!==read("proofs/"+file)) throw Error("Candidate mismatch for "+file);
  console.log(file,Buffer.byteLength(actual,"utf8"));
}
