import OddRareMass

namespace Erdos132.TenMeasuredCarriers
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

/-- At high width the global frequency budget alone handles the ten-core
branches. No structure of the ten-site input is used in this theorem. -/
theorem eleven_labels_many_rare (A : Finset (EuclideanSpace ℝ (Fin 2))) (lo : 11≤A.card) (hi : A.card≤21)
    (many : 11≤(A.offDiag.image (fun p => dist p.1 p.2)).card) :
    (A.card≤16 → 5≤(rareDistances A).card) ∧
    (A.card≤18 → 4≤(rareDistances A).card) ∧
    (A.card≤20 → 3≤(rareDistances A).card) ∧ 2≤(rareDistances A).card := by
  classical
  let n:=A.card
  let D:=A.offDiag.image (fun p => dist p.1 p.2)
  let R:=rareDistances A
  have incl : R⊆D := Finset.filter_subset _ _
  have partition := Finset.card_sdiff_add_card_eq_card incl
  let mass:=∑ d∈R,pairMultiplicity A d
  have paid : R.card≤mass := by
    calc
      R.card=∑ _d∈R,1 := by simp
      _ ≤ mass := Finset.sum_le_sum (fun d hd=>(Finset.mem_filter.mp hd).2.1)
  have budget:=Erdos132.FrequencyBudget.weighted_rare_budget A
  change 2*(n+1)*(D \ R).card+2*mass≤n*(n-1) at budget
  change 11≤D.card at many
  change (n≤16→5≤R.card) ∧ (n≤18→4≤R.card) ∧ (n≤20→3≤R.card) ∧ 2≤R.card
  have nc : n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 ∨ n=19 ∨ n=20 ∨ n=21 := by
    dsimp [n]; omega
  rcases nc with h|h|h|h|h|h|h|h|h|h|h <;> rw [h] at budget ⊢ <;> norm_num at budget ⊢ <;> omega

#print axioms eleven_labels_many_rare
end Erdos132.TenMeasuredCarriers
