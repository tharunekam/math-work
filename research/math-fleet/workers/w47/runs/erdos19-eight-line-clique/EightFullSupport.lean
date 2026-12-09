import AllEightMeanings
import EightPhysicalWheel
import EightFinFamily

namespace Erdos19.EightSearch
open scoped BigOperators
open Erdos19.EightGraph E19Certificate

private theorem family_union {L : Family} (label : Vertex ≃ ↥(large L)) :
    unionOf (fun i => (label i).val)=(large L).biUnion id := by
  ext x
  simp only [unionOf,Finset.mem_biUnion,Finset.mem_univ,true_and,id_eq]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨(label i).val,(label i).property,hi⟩
  · rintro ⟨b,hb,member⟩
    refine ⟨label.symm ⟨b,hb⟩,?_⟩
    simpa only [label.apply_symm_apply] using member

private theorem transfer_five {L : Family} (label : Vertex ≃ ↥(large L))
    (five : FiveColorable (fun i => (label i).val)) :
    ∃ c : ↥(large L) → Fin 5,∀ A B : ↥(large L),A≠B →
      (A.val∩B.val).Nonempty → c A≠c B := by
  obtain ⟨color,proper⟩:=five
  refine ⟨fun A=>color (label.symm A),?_⟩
  intro A B different meet
  exact proper _ _ (fun h => different (label.symm.injective h))
    (by simpa only [label.apply_symm_apply] using meet)

/-- The thirteen-color conclusion for exactly eight large lines on all thirteen
points, with the registered size/pair constraints and no five-coloring of large
lines. The six-clique used for the geometric census is derived internally. -/
theorem color_eight_full_support (L : Family) (eight : (large L).card=8)
    (minimum : ∀ a∈L,2≤a.card)
    (linear : ∀ a∈L,∀ b∈L,a≠b → (a∩b).card≤1)
    (cover : ∀ i j : Point,i≠j → ∃ a∈L,i∈a ∧ j∈a)
    (many : 55≤L.card) (cap : ∀ a∈L,a.card≤5)
    (support : ((large L).biUnion id).card=13)
    (noFive : ¬∃ c : ↥(large L) → Fin 5,∀ A B : ↥(large L),A≠B →
      (A.val∩B.val).Nonempty → c A≠c B) :
    ∃ c : L → Fin 13,∀ A B : L,A≠B → (A.val∩B.val).Nonempty → c A≠c B := by
  classical
  let label : Vertex ≃ ↥(large L) := Fintype.equivOfCardEq (by simpa using eight.symm)
  let rows:=fun i : Vertex => (label i).val
  obtain ⟨s,a,h⟩:=realized_eight_graph (physicalBits rows)
  cases s with
  | six =>
    exact color_eight_with_six_clique L (a.equiv.trans label)
      (fun i j hi hj ne => six_of_shape h hi hj ne) minimum linear cover many cap support
  | matching => exact False.elim (noFive (transfer_five label (five_of_matching h)))
  | triangle => exact False.elim (noFive (transfer_five label (five_of_triangle h)))
  | four => exact False.elim (noFive (transfer_five label (five_of_four h)))
  | wheel =>
    have pair:=E19PairBudget.budget_23 L minimum linear cover many
    have sizes (b : Block) (hb : b∈large L) : 3≤b.card ∧ b.card≤5 :=
      ⟨(Finset.mem_filter.mp hb).2,cap _ (Finset.mem_filter.mp hb).1⟩
    have gross:=Erdos19.EightLines.eight_line_incidence_budget (large L) eight sizes pair
    have total : (∑ i : Vertex,(rows i).card)≤26 := by
      calc
        _ = ∑ A : ↥(large L),A.val.card := Equiv.sum_comp label _
        _ = ∑ b∈large L,b.card :=
          (Finset.sum_subtype (large L) (fun _ => Iff.rfl) Finset.card).symm
        _ ≤ 26 := gross
    have bound:=support_of_wheel h total
    change (unionOf (fun i => (label i).val)).card≤12 at bound
    rw [family_union label,support] at bound
    omega

#print axioms color_eight_full_support
end Erdos19.EightSearch
