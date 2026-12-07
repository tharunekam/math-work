import AmbientPairCharge
import RelativeAmbientLoss

namespace Erdos132.AmbientNewLabels
open Finset FrequentInsertion AmbientPairCharge
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

private theorem twice_tri (t : ℕ) : 2*RelativeMirrorBudget.triangular t+t=t*t := by
  induction t with
  | zero => simp [RelativeMirrorBudget.triangular]
  | succ t ih =>
    simp only [RelativeMirrorBudget.triangular]
    nlinarith only [ih]

/-- Of the labels born in a tower obeying the field spoke bounds, at
most one per arbitrary extra site can become globally popular. -/
theorem charge (U : ℕ → Finset Plane) (p : ℕ → Plane) (s : ℕ) (E : Finset Plane)
    (base : 2 ≤ (U 0).card) (sites : (U s).card=(U 0).card+s) (dis : Disjoint (U s) E)
    (step : ∀ i < s, U (i+1)=insert (p i) (U i))
    (two : ∀ i < s, ∀ d, (row (U i) (p i) d).card ≤ 2)
    (old : ∀ i < s, ∀ S : Finset ℝ, S ⊆ labels (U i) →
      (∑ d∈S,(row (U i) (p i) d).card) ≤ 1) :
    (labels (U s)).card ≤ (labels (U 0)).card + (rareDistances (U s ∪ E)).card + E.card ∧
    ∀ k : ℕ, (U s ∪ E).card=k+1 →
      2*k*(labels (U s)).card+E.card*(E.card+1) ≤
        2*k*((labels (U 0)).card+(rareDistances (U s ∪ E)).card)+2*s+2*E.card*(U s ∪ E).card := by
  classical
  let W := U s
  let A := W ∪ E
  let X := labels W \ labels (U 0)
  let P := X ∩ popular A
  have size : A.card=W.card+E.card := card_union_of_disjoint dis
  have fresh : ∀ d∈P, d∉labels (U 0) := fun _ hd => (mem_sdiff.mp (mem_inter.mp hd).1).2
  have birth := birth_bound U p s step two old P fresh
  have app := append_bound W E P
  have pop : (A.card+1)*P.card ≤ mass A P := by
    calc
      _ = ∑ _d∈P,A.card+1 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun d hd => (mem_filter.mp (mem_inter.mp hd).2).2)
  change mass W P ≤ 2*P.card+s at birth
  change mass A P ≤ mass W P+E.card*W.card+RelativeMirrorBudget.triangular E.card at app
  have total : 2*E.card*W.card+2*RelativeMirrorBudget.triangular E.card+E.card*(E.card+1) =
      2*E.card*A.card := by
    rw [size]
    nlinarith only [twice_tri E.card]
  have cap : P.card ≤ E.card := RelativeAmbientLoss.popular_cap base
    (show A.card=(U 0).card+s+E.card by rw [size]; change (U s).card+_= _; rw [sites])
    (by nlinarith only [pop,birth,app,total])
  have cover : X ⊆ rareDistances A ∪ P := by
    intro d dx
    have dw := (mem_sdiff.mp dx).1
    obtain ⟨⟨x,y⟩,hm,eq⟩ := mem_image.mp dw
    obtain ⟨xw,yw,ne⟩ := mem_offDiag.mp hm
    have da : d∈labels A := mem_image.mpr ⟨(x,y),mem_offDiag.mpr
      ⟨mem_union_left _ xw,mem_union_left _ yw,ne⟩,eq⟩
    by_cases high : A.card < pairMultiplicity A d
    · exact mem_union_right _ (mem_inter.mpr ⟨dx,mem_filter.mpr ⟨da,high⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨da,CollinearRare.realized_pos da,le_of_not_gt high⟩)
  have others := (card_le_card cover).trans (card_union_le _ _)
  have diff : labels W ⊆ labels (U 0) ∪ X := by
    intro d dw
    by_cases h : d∈labels (U 0)
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨dw,h⟩)
  have lost := (card_le_card diff).trans (card_union_le _ _)
  have amount : (labels W).card ≤ (labels (U 0)).card + (rareDistances A).card + P.card := by omega
  constructor
  · change (labels W).card ≤ (labels (U 0)).card + (rareDistances A).card + E.card
    omega
  · intro k pred
    change A.card=k+1 at pred
    change 2*k*(labels W).card+E.card*(E.card+1) ≤
      2*k*((labels (U 0)).card+(rareDistances A).card)+2*s+2*E.card*A.card
    have mono := Nat.mul_le_mul_left (2*k) amount
    rw [pred] at pop total ⊢
    nlinarith only [mono,pop,birth,app,total]

theorem counted (U : ℕ → Finset Plane) (p : ℕ → Plane) (s : ℕ) (E : Finset Plane)
    (base : 2 ≤ (U 0).card) (sites : (U s).card=(U 0).card+s) (dis : Disjoint (U s) E)
    (step : ∀ i < s, U (i+1)=insert (p i) (U i))
    (two : ∀ i < s, ∀ d, (row (U i) (p i) d).card ≤ 2)
    (old : ∀ i < s, ∀ S : Finset ℝ, S ⊆ labels (U i) →
      (∑ d∈S,(row (U i) (p i) d).card) ≤ 1) :
    (labels (U s)).card ≤ (labels (U 0)).card + (rareDistances (U s ∪ E)).card + E.card :=
  (charge U p s E base sites dis step two old).1

end Erdos132.AmbientNewLabels
#print axioms Erdos132.AmbientNewLabels.charge
#print axioms Erdos132.AmbientNewLabels.counted
