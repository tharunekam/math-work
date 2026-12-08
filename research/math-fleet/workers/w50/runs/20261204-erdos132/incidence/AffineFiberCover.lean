module
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public section

namespace Erdos132.AffineFiberCover

open Finset
open scoped Classical

/-- Fibers of a surjective additive homomorphism occupy exactly
the reciprocal of the target cardinality. -/
theorem card_mul_fiber {G H : Type*} [AddGroup G] [AddGroup H]
    [Fintype G] [Fintype H] [DecidableEq H] (f : G →+ H) (onto : Function.Surjective f)
    (target : H) : Fintype.card H*(univ.filter (fun x : G => f x=target)).card=Fintype.card G := by
  classical
  have equal (h : H) : (univ.filter (fun x : G => f x=h)).card=
      (univ.filter (fun x : G => f x=target)).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (onto h) (onto target)
  calc
    _ = ∑ _h ∈ (univ : Finset H), (univ.filter (fun x : G => f x=target)).card := by simp
    _ = ∑ h ∈ (univ : Finset H), (univ.filter (fun x : G => f x=h)).card :=
      sum_congr rfl (fun h _ => (equal h).symm)
    _ = (univ : Finset G).card :=
      (card_eq_sum_card_fiberwise (f := f) (fun x (_ : x ∈ (univ : Finset G)) => mem_univ (f x))).symm
    _ = Fintype.card G := card_univ

/-- Covering by affine fibers of codimensions one and two in a finite
parameter group gives q² ≤ q times the first count plus the second count. -/
theorem mixed_cover {G F ι κ : Type*} [AddGroup G] [AddGroup F] [Fintype G] [Fintype F]
    (I : Finset ι) (J : Finset κ) (f : ι → G →+ F) (g : κ → G →+ F × F)
    (a : ι → F) (b : κ → F × F)
    (onto₁ : ∀ i ∈ I, Function.Surjective (f i))
    (onto₂ : ∀ j ∈ J, Function.Surjective (g j))
    (cover : ∀ x : G, (∃ i ∈ I, f i x=a i) ∨ (∃ j ∈ J, g j x=b j)) :
    (Fintype.card F)^2 ≤ Fintype.card F*I.card+J.card := by
  classical
  let q := Fintype.card F
  let m := Fintype.card G
  let Z₁ (i : ι) := univ.filter (fun x : G => f i x=a i)
  let Z₂ (j : κ) := univ.filter (fun x : G => g j x=b j)
  have inclusion : (univ : Finset G) ⊆ I.biUnion Z₁ ∪ J.biUnion Z₂ := by
    intro x _
    rcases cover x with ⟨i,hi,e⟩ | ⟨j,hj,e⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
  have nodes : m ≤ (∑ i ∈ I, (Z₁ i).card)+(∑ j ∈ J, (Z₂ j).card) := calc
    m = (univ : Finset G).card := card_univ.symm
    _ ≤ _ := (card_le_card inclusion).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_biUnion_le card_biUnion_le))
  have h₁ (i : ι) (hi : i ∈ I) : q^2*(Z₁ i).card=q*m := by
    have eq : q*(Z₁ i).card=m := card_mul_fiber (f i) (onto₁ i hi) (a i)
    rw [pow_two,Nat.mul_assoc,eq]
  have h₂ (j : κ) (hj : j ∈ J) : q^2*(Z₂ j).card=m := by
    have eq := card_mul_fiber (g j) (onto₂ j hj) (b j)
    simpa only [q,m,Z₂,Fintype.card_prod,pow_two] using eq
  have total : q^2*m≤(q*I.card+J.card)*m := calc
    q^2*m ≤ q^2*((∑ i ∈ I, (Z₁ i).card)+(∑ j ∈ J, (Z₂ j).card)) :=
      Nat.mul_le_mul_left _ nodes
    _ = (∑ i ∈ I, q^2*(Z₁ i).card)+(∑ j ∈ J, q^2*(Z₂ j).card) := by
      rw [Nat.mul_add,Finset.mul_sum,Finset.mul_sum]
    _ = (∑ _i ∈ I, q*m)+(∑ _j ∈ J, m) :=
      congrArg₂ (fun x y : ℕ => x+y) (sum_congr rfl h₁) (sum_congr rfl h₂)
    _ = (q*I.card+J.card)*m := by
      rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.add_mul]
      ac_rfl
  exact Nat.le_of_mul_le_mul_right total (Fintype.card_pos (α := G))

end Erdos132.AffineFiberCover

#print axioms Erdos132.AffineFiberCover.card_mul_fiber
#print axioms Erdos132.AffineFiberCover.mixed_cover
