import SparseCore
import HistoricalCover

namespace Green17Bridge.Parity1242
open Green17Bridge.Historical

set_option maxRecDepth 300000
set_option maxHeartbeats 0

private def base : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true)]

private def small0 : List (Literal Nat) := [(261, true), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (272, false), (274, true), (206, true)]
private def rows0 : List Sparse.Origin := [
  .guard (261, true),
  .guard (246, false),
  .guard (250, false),
  .guard (252, false),
  .guard (254, false),
  .guard (256, false),
  .guard (258, false),
  .guard (260, false),
  .guard (262, false),
  .guard (264, false),
  .guard (266, false),
  .guard (268, false),
  .guard (272, false),
  .guard (274, true),
  .guard (206, true),
  .end277,
  .end276,
  .red 54 151,
  .pair 16,
  .pair 3,
  .red 12 248,
  .red 67 138,
  .red 33 206,
  .pair 71,
  .pair 35,
  .blue 1 240]

private theorem excluded0 : ExcludesCube counterexampleCNF small0 :=
  Sparse.exclude rows0 small0
    [([], (List.range rows0.length).map (· + 1))] (by decide +kernel) (by decide +kernel)

private def small1 : List (Literal Nat) := [(261, true), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (272, false), (274, true), (240, false), (242, false)]
private def rows1 : List Sparse.Origin := [
  .guard (261, true),
  .guard (246, false),
  .guard (250, false),
  .guard (252, false),
  .guard (254, false),
  .guard (256, false),
  .guard (258, false),
  .guard (260, false),
  .guard (262, false),
  .guard (264, false),
  .guard (266, false),
  .guard (268, false),
  .guard (272, false),
  .guard (274, true),
  .guard (240, false),
  .guard (242, false),
  .end277,
  .end276,
  .pair 16,
  .pair 3,
  .red 12 248,
  .blue 1 240]

private theorem excluded1 : ExcludesCube counterexampleCNF small1 :=
  Sparse.exclude rows1 small1
    [([], (List.range rows1.length).map (· + 1))] (by decide +kernel) (by decide +kernel)

private def small2 : List (Literal Nat) := [(261, true), (244, true)]
private def rows2 : List Sparse.Origin := [
  .guard (261, true),
  .guard (244, true),
  .end277,
  .end276,
  .pair 16]

private theorem excluded2 : ExcludesCube counterexampleCNF small2 :=
  Sparse.exclude rows2 small2
    [([], (List.range rows2.length).map (· + 1))] (by decide +kernel) (by decide +kernel)

private theorem withExtras {f : Nat → Bool} {small extras : List (Literal Nat)}
    (hm : MatchesCube f ((historicalTree.guards [])[1242]!))
    (more : MatchesCube f extras)
    (inside : small.all (fun l => (base ++ extras).contains l) = true) : MatchesCube f small := by
  have eq : base = (historicalTree.guards [])[1242]! := by decide +kernel
  rw [← eq] at hm
  intro l hl
  have h : l ∈ base ++ extras := by simpa using List.all_eq_true.mp inside l hl
  rcases List.mem_append.mp h with h | h
  · exact hm l h
  · exact more l h

theorem blue207 {f : Nat → Bool} (hf : counterexampleCNF.eval f = true)
    (hm : MatchesCube f ((historicalTree.guards [])[1242]!)) : f 206 = false := by
  cases h : f 206 with
  | false => rfl
  | true =>
    exfalso
    apply excluded0 f hf
    apply withExtras (extras := [(206,true)]) hm _ (by decide +kernel)
    intro l hl
    rcases List.mem_singleton.mp hl with rfl
    exact h

theorem red241_or_red243 {f : Nat → Bool} (hf : counterexampleCNF.eval f = true)
    (hm : MatchesCube f ((historicalTree.guards [])[1242]!)) : f 240 = true ∨ f 242 = true := by
  cases ha : f 240 with
  | true => exact Or.inl rfl
  | false =>
    cases hb : f 242 with
    | true => exact Or.inr rfl
    | false =>
      exfalso
      apply excluded1 f hf
      apply withExtras (extras := [(240,false),(242,false)]) hm _ (by decide +kernel)
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ha
      · rcases List.mem_singleton.mp hl with rfl
        exact hb

theorem blue245 {f : Nat → Bool} (hf : counterexampleCNF.eval f = true)
    (hm : MatchesCube f ((historicalTree.guards [])[1242]!)) : f 244 = false := by
  cases h : f 244 with
  | false => rfl
  | true =>
    exfalso
    apply excluded2 f hf
    apply withExtras (extras := [(244,true)]) hm _ (by decide +kernel)
    intro l hl
    rcases List.mem_singleton.mp hl with rfl
    exact h

end Green17Bridge.Parity1242

#print axioms Green17Bridge.Parity1242.blue207
#print axioms Green17Bridge.Parity1242.red241_or_red243
#print axioms Green17Bridge.Parity1242.blue245
