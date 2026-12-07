"use strict";
function renderSharp(input) {
  const ls = [
    "import MathFleet.W406.RegisteredCutoff",
    "import MathFleet.W406.TerminalPersistence",
    "import MathFleet.W406.LucasArithmetic.PrimalityAPI", "",
    "/-! Nine distinct nonterminal arithmetic histories for the registered finite-43 state.",
    "Each uses all 46 edges and reaches prime 4115825761. Their finite optimality is",
    "a separate numerical result. TheBarLab supplied the recurrence, W43/W36 the",
    "search root, and W114 the original exact-arithmetic proof design. -/", "",
    "namespace MathFleet.W406.FullFuel.Sharp",
    "open Finset MathFleet.W406.RegisteredEndpoint MathFleet.W406.TraceRatio",
    "open MathFleet.W406.PrimeCertificates", "",
    "set_option maxRecDepth 65536", "set_option maxHeartbeats 15000000", "",
    "private theorem p2 : Nat.Prime 2 := Nat.prime_two"
  ];
  for (const {n,witness,factors} of input.certs.slice(1)) {
    const all = factors.reduceRight((tail,p) => "⟨p"+p+", "+tail+"⟩", "True.intro");
    ls.push("private theorem p"+n+" : Nat.Prime "+n+" :=",
      "  certify_of_checks "+n+" "+witness+" ["+factors.join(",")+"] "+all+" (by decide +kernel)");
  }
  ls.push("", "private def s0 := start", "private def w0 : List Nat := []",
    "private theorem r0 : Run s0 w0 := .root", "");
  for (const [i,r] of input.rows.entries()) {
    if (r.parent === null) continue;
    const h = r.parent, U = r.ordinary.length ? "{"+r.ordinary.join(",")+"}" : "∅";
    ls.push("private def s"+i+" := next s"+h+" "+r.prime+" "+r.k+" "+r.j+" ("+U+" : Finset Nat)",
      "private def w"+i+" := "+r.prime+" :: w"+h,
      "private theorem r"+i+" : Run s"+i+" w"+i+" :=",
      "  Run.step (k := "+r.k+") (j := "+r.j+") (U := "+U+") r"+h+" p"+r.prime+" (by decide +kernel)",
      "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)", "");
  }
  ls.push("/-- Coordinates of the common registered prime-383 prefix of all nine words. -/",
    "theorem registered383_coordinates :",
    "    let s := evaluate [383,151,127,61,47]",
    "    s.remaining = 41 ∧ s.floor = 383 ∧ s.threes = 0 ∧ s.scale = 2^46 ∧",
    "      s.support = ({13,43,47,61,127,151,383} : Finset Nat) := by",
    "  have state : evaluate [383,151,127,61,47] = s5 := r5.evaluates",
    "  dsimp only",
    "  rw [state]",
    "  decide +kernel",
    "");
  ls.push("def words : List (List Nat) := ["+input.ends.map(n=>"w"+n).join(",")+"]", "",
    "def FullHistory (ps : List Nat) : Prop :=",
    "  ∃ s : Position, Run s ps ∧ NonterminalPrefixes s ps ∧ ps.length = 46 ∧",
    "    s.remaining = 0 ∧ s.threes = 0 ∧ s.floor = "+input.ceiling+" ∧",
    "    s.scale < twiceK s.threes s.support", "",
    "theorem nine_distinct : words.length = 9 ∧ words.Nodup := by decide +kernel", "",
    "theorem histories (ps : List Nat) (member : ps ∈ words) : FullHistory ps := by",
    "  simp only [words, List.mem_cons, List.not_mem_nil, or_false] at member",
    "  rcases member with "+input.ends.map(()=>"rfl").join(" | "));
  for (const n of input.ends) {
    ls.push("  · have strict : s"+n+".scale < twiceK s"+n+".threes s"+n+".support := by decide +kernel",
      "    exact ⟨s"+n+", r"+n+", nonterminal_of_endpoint r"+n+" strict, rfl, rfl, rfl, rfl, strict⟩");
  }
  ls.push("",
    "theorem registered_cuts",
    "    (registered : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H2)",
    "    {ps : List Nat} (member : ps ∈ words) : Within PricedCut ps := by",
    "  obtain ⟨s,_,history,_,zero,_,_,_⟩ := histories ps member",
    "  apply registered_cutoff_of_history history zero _ registered",
    "  have verified : words.all (fun w => w.all (fun p => decide (1 ≤ twos (p+1) ∧",
    "      2^(twos (p+1)) ≤ p+1 ∧ p ∉ ({23,137,547} : Finset ℕ)))) = true := by decide +kernel",
    "  have valid := List.all_eq_true.mp verified ps member",
    "  exact fun p hp => of_decide_eq_true (List.all_eq_true.mp valid p hp)", "",
    "#print axioms nine_distinct", "#print axioms histories", "#print axioms registered_cuts",
    "end MathFleet.W406.FullFuel.Sharp", "");
  return ls.join("\n");
}
process.stdout.write(renderSharp(require("./nine-histories.json")));
