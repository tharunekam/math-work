import TriangleLists

open Finset

namespace W64.PairPalette.Examples

private def sixPairs : Finset (Finset (Fin 6)) := {{0,1},{2,3},{4,5}}
private def sixHeavy : Finset (Finset (Fin 6)) := {{0,2,4},{0,3,5},{1,2,5},{1,3,4}}
private def sixColor (e : Finset (Fin 6)) : Fin 6 :=
  if e = {0,2,4} then 0 else if e = {0,3,5} then 1 else if e = {1,2,5} then 2 else 3

private def left : Finset (Fin 13) := {0,1,2,3,4,5}
private def right : Finset (Fin 13) := {6,7,8,9,10,11}
private def thirteenHeavy : Finset (Finset (Fin 13)) := {left,right}
private def thirteenPairs : Finset (Finset (Fin 13)) :=
  right.biUnion (fun v => {{0,v},{1,v}})
private def thirteenColor (e : Finset (Fin 13)) : Fin 13 := if e = left then 0 else 1

/-- Finite test of linearity examines only members of the explicitly listed family. -/
private def conflicts {n : ℕ} (K : Finset (Finset (Fin n))) :=
  K.filter (fun a => ((K.erase a).filter (fun b => 1 < (a ∩ b).card)).Nonempty)

/-- Three disjoint pairs cannot have distinct list representatives at n=6:
four linearly arranged triples leave only two colors. -/
theorem six_parameter_counts :
    sixPairs.card = 3 ∧ sixHeavy.card = 4 ∧ (sixHeavy.image sixColor).card = 4 ∧
    conflicts (sixPairs ∪ sixHeavy) = ∅ ∧
    (sixPairs.biUnion (supportList sixHeavy sixColor)).card = 2 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
/-- At n=13, twelve pairs between two disjoint heavy supports share only
eleven available colors. The n−2 distinct-representative bound is sharp. -/
theorem thirteen_parameter_counts :
    thirteenPairs.card = 12 ∧ thirteenHeavy.card = 2 ∧ (thirteenHeavy.image thirteenColor).card = 2 ∧
    conflicts (thirteenPairs ∪ thirteenHeavy) = ∅ ∧
    (thirteenPairs.biUnion (supportList thirteenHeavy thirteenColor)).card = 11 := by decide

private theorem no_representatives {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (few : (P.biUnion (supportList H c)).card < P.card) :
    ¬ ∃ f : P → Fin n, Function.Injective f ∧ ∀ e : P, f e ∈ supportList H c e.val := by
  rintro ⟨f,inj,good⟩
  have cap : (univ : Finset P).card ≤ (P.biUnion (supportList H c)).card := by
    apply card_le_card_of_injOn f
    · intro e _
      exact mem_biUnion.mpr ⟨e.val,e.property,good e⟩
    · exact inj.injOn
  simp only [card_univ,Fintype.card_coe] at cap
  omega

theorem six_no_distinct_representatives :
    ¬ ∃ f : sixPairs → Fin 6, Function.Injective f ∧ ∀ e, f e ∈ supportList sixHeavy sixColor e.val :=
  no_representatives sixPairs sixHeavy sixColor (by decide)

theorem thirteen_no_distinct_representatives :
    ¬ ∃ f : thirteenPairs → Fin 13, Function.Injective f ∧
      ∀ e, f e ∈ supportList thirteenHeavy thirteenColor e.val :=
  no_representatives thirteenPairs thirteenHeavy thirteenColor (by
    obtain ⟨count,_,_,_,colors⟩ := thirteen_parameter_counts
    omega)

end W64.PairPalette.Examples
