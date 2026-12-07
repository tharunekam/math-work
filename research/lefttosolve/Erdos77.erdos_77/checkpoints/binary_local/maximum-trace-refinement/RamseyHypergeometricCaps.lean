import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos77Sampling

open Finset

variable {P F : Type*} [DecidableEq P]

/-- Exact hypergeometric fiber, proved by splitting a chosen subset
into its members inside and outside a specified set. -/
theorem level_card (A H : Finset P) (sub : H⊆A) (r i : ℕ) (ir : i≤r) :
    ((A.powersetCard r).filter (fun S => (S∩H).card=i)).card =
      H.card.choose i*(A.card-H.card).choose (r-i) := by
  classical
  let L := (A.powersetCard r).filter (fun S => (S∩H).card=i)
  let R := H.powersetCard i ×ˢ (A\H).powersetCard (r-i)
  have split (X Y : Finset P) (hx : X⊆H) (hy : Y⊆A\H) :
      (X∪Y)∩H=X ∧ (X∪Y)\H=Y := by
    constructor <;> ext p
    · simp only [Finset.mem_inter,Finset.mem_union]
      constructor
      · rintro ⟨u,v⟩
        rcases u with x|y
        · exact x
        · exact False.elim ((Finset.mem_sdiff.mp (hy y)).2 v)
      · intro x
        exact ⟨Or.inl x,hx x⟩
    · simp only [Finset.mem_sdiff,Finset.mem_union]
      constructor
      · rintro ⟨u,v⟩
        rcases u with x|y
        · exact False.elim (v (hx x))
        · exact y
      · intro y
        exact ⟨Or.inr y,(Finset.mem_sdiff.mp (hy y)).2⟩
  have count : L.card=R.card := by
    apply Finset.card_bij' (fun S _ => (S∩H,S\H)) (fun p _ => p.1∪p.2)
    · intro S hs
      have h := Finset.mem_filter.mp hs
      have d := Finset.mem_powersetCard.mp h.1
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,h.2⟩,
        Finset.mem_powersetCard.mpr ⟨?_,?_⟩⟩
      · intro p hp
        have u := Finset.mem_sdiff.mp hp
        exact Finset.mem_sdiff.mpr ⟨d.1 u.1,u.2⟩
      · rw [Finset.card_sdiff,Finset.inter_comm,d.2,h.2]
    · intro p hp
      have h := Finset.mem_product.mp hp
      have X := Finset.mem_powersetCard.mp h.1
      have Y := Finset.mem_powersetCard.mp h.2
      have eqs := split p.1 p.2 X.1 Y.1
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,by rw [eqs.1]; exact X.2⟩
      · exact Finset.union_subset (X.1.trans sub) (Y.1.trans Finset.sdiff_subset)
      · have dis : Disjoint p.1 p.2 := Finset.disjoint_left.mpr
          (fun _ hx hy => (Finset.mem_sdiff.mp (Y.1 hy)).2 (X.1 hx))
        rw [Finset.card_union_of_disjoint dis,X.2,Y.2]
        omega
    · intro S _
      ext p
      simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
      tauto
    · intro p hp
      have h := Finset.mem_product.mp hp
      have eqs := split p.1 p.2 (Finset.mem_powersetCard.mp h.1).1 (Finset.mem_powersetCard.mp h.2).1
      exact Prod.ext eqs.1 eqs.2
  simpa only [L,R,Finset.card_product,Finset.card_powersetCard,Finset.card_sdiff_of_subset sub] using count

/-- Simultaneous upper capacities on arbitrary (possibly overlapping)
faces from the exact integer union bound for sampling without replacement. -/
theorem exists_residual (A : Finset P) (faces : Finset F) (hit : F → Finset P)
    (inside : ∀ f∈faces,hit f⊆A) (r : ℕ) (cap : F → ℕ)
    (room : (∑ f∈faces, ∑ i∈(Finset.range (r+1)).filter (cap f<·),
      (hit f).card.choose i*(A.card-(hit f).card).choose (r-i)) < A.card.choose r) :
    ∃ S⊆A,S.card=r ∧ ∀ f∈faces,(S∩hit f).card≤cap f := by
  classical
  let samples := A.powersetCard r
  let bad := fun f => samples.filter (fun S => cap f<(S∩hit f).card)
  have fibers (f : F) (hf : f∈faces) : (bad f).card=
      ∑ i∈(Finset.range (r+1)).filter (cap f<·),
        (hit f).card.choose i*(A.card-(hit f).card).choose (r-i) := by
    let indices := (Finset.range (r+1)).filter (cap f<·)
    let statistic := fun S : Finset P => (S∩hit f).card
    have eq : bad f=samples.filter (fun S => statistic S∈indices) := by
      ext S
      change S∈samples.filter _ ↔ S∈samples.filter _
      rw [Finset.mem_filter,Finset.mem_filter]
      constructor
      · rintro ⟨hs,v⟩
        have n := (Finset.mem_powersetCard.mp hs).2
        have lim := Finset.card_le_card (show S∩hit f ⊆ S from Finset.inter_subset_left)
        exact ⟨hs,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [statistic]; omega),v⟩⟩
      · rintro ⟨hs,v⟩
        exact ⟨hs,(Finset.mem_filter.mp v).2⟩
    rw [eq,← Finset.sum_card_fiberwise_eq_card_filter]
    apply Finset.sum_congr rfl
    intro i hi
    have ir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact level_card A (hit f) (inside f hf) r i (by omega)
  by_contra none
  have covered : samples⊆faces.biUnion bad := by
    intro S hS
    by_contra uncovered
    have d := Finset.mem_powersetCard.mp hS
    apply none
    refine ⟨S,d.1,d.2,?_⟩
    intro f hf
    exact Nat.le_of_not_gt (fun v => uncovered (Finset.mem_biUnion.mpr
      ⟨f,hf,Finset.mem_filter.mpr ⟨hS,v⟩⟩))
  have union := (Finset.card_le_card covered).trans Finset.card_biUnion_le
  have eq := Finset.sum_congr rfl fibers
  rw [eq] at union
  have count : samples.card=A.card.choose r := Finset.card_powersetCard ..
  rw [count] at union
  exact (Nat.not_lt_of_ge union) room

end Erdos77Sampling

#print axioms Erdos77Sampling.level_card
#print axioms Erdos77Sampling.exists_residual
