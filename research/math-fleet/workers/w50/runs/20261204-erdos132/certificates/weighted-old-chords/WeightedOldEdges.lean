import Mathlib

namespace Erdos132.WeightedOldEdges

open scoped BigOperators Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A set of arcs has at most the number of rows times a uniform row bound. -/
theorem row_bound (X A : Finset α) (P : Finset β) (d : α → α → β) (M : ℕ)
    (rows : ∀ x ∈ X, (A.filter fun y => d x y ∈ P).card ≤ M) :
    ((X ×ˢ A).filter fun e => d e.1 e.2 ∈ P).card ≤ X.card * M := by
  classical
  let O := (X ×ˢ A).filter fun e => d e.1 e.2 ∈ P
  have maps : Set.MapsTo Prod.fst (↑O : Set (α × α)) (↑X : Set α) :=
    fun e he => (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  calc
    O.card = ∑ x ∈ X, (O.filter fun e => e.1 = x).card :=
      Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _x ∈ X, M := by
      apply Finset.sum_le_sum
      intro x hx
      have sub : (O.filter fun e => e.1=x) ⊆
          (A.filter fun y => d x y ∈ P).image (fun y => (x,y)) := by
        rintro ⟨w,y⟩ hw
        obtain ⟨wo, rfl⟩ := Finset.mem_filter.mp hw
        obtain ⟨wa,hit⟩ := Finset.mem_filter.mp wo
        exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr
          ⟨(Finset.mem_product.mp wa).2,hit⟩,rfl⟩
      exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (rows x hx))
    _ = X.card * M := by simp

/-- Each frequent label needs fresh arcs outside the bounded-degree subset.
An arc with two eligible owners is covered only twice across the two directions. -/
theorem charge (A U X : Finset α) (P : Finset β) (d : α → α → β) (M : ℕ)
    (symm : ∀ x y, d x y = d y x)
    (popular : ∀ c ∈ P, 2 * A.card < (A.offDiag.filter fun e => d e.1 e.2 = c).card)
    (internal : ∀ c ∈ P, ((U ×ˢ U).filter fun e => d e.1 e.2 = c).card ≤ 2 * U.card)
    (covered : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → d x y ∈ P →
      (x ∈ U ∧ y ∈ U) ∨ x ∈ X ∨ y ∈ X)
    (rows : ∀ x ∈ X, (A.filter fun y => d x y ∈ P).card ≤ M) :
    P.card * (2 * A.card + 1) ≤ P.card * (2 * U.card) + 2 * (X.card * M) := by
  classical
  let E := A.offDiag.filter fun e => d e.1 e.2 ∈ P
  let I := (U ×ˢ U).filter fun e => d e.1 e.2 ∈ P
  let O := (X ×ˢ A).filter fun e => d e.1 e.2 ∈ P
  let label (e : α × α) := d e.1 e.2
  have split (T : Finset (α × α)) :
      (T.filter fun e => label e ∈ P).card =
      ∑ c ∈ P, (T.filter fun e => label e = c).card := by
    exact (Finset.sum_card_fiberwise_eq_card_filter T P label).symm
  have lower : P.card * (2*A.card+1) ≤ E.card := by
    calc
      _ = ∑ _c ∈ P, (2*A.card+1) := by simp
      _ ≤ ∑ c ∈ P, (A.offDiag.filter fun e => label e=c).card :=
        Finset.sum_le_sum (fun c hc => popular c hc)
      _ = E.card := (split A.offDiag).symm
  have upper : I.card ≤ P.card * (2*U.card) := by
    calc
      _ = ∑ c ∈ P, ((U ×ˢ U).filter fun e => label e=c).card := split (U ×ˢ U)
      _ ≤ ∑ _c ∈ P, (2*U.card) := Finset.sum_le_sum (fun c hc => internal c hc)
      _ = _ := by simp
  have sub : E ⊆ (I ∪ O) ∪ O.image Prod.swap := by
    rintro ⟨x,y⟩ he
    obtain ⟨off,hit⟩ := Finset.mem_filter.mp he
    obtain ⟨hx,hy,hxy⟩ := Finset.mem_offDiag.mp off
    rcases covered x hx y hy hxy hit with inn | left | right
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr inn,hit⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨left,hy⟩,hit⟩))
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(y,x),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨right,hx⟩,by simpa only [symm y x] using hit⟩,rfl⟩
  have bound : O.card ≤ X.card*M := row_bound X A P d M rows
  have count := Finset.card_le_card sub
  have unions := Finset.card_union_le (I∪O) (O.image Prod.swap)
  have sides := Finset.card_union_le I O
  have image : (O.image Prod.swap).card ≤ O.card := Finset.card_image_le
  omega

/-- The strict residual degree budget cancels the number of outside sites. -/
theorem cancel {n u x k M P : ℕ} (part : n=u+k) (owners : x≤k)
    (edges : P*(2*n+1)≤P*(2*u)+2*(x*(M+1))) : P≤M := by
  by_contra! large
  have lhs : (M+1)*(2*k+1)≤P*(2*k+1) := Nat.mul_le_mul_right _ large
  have rhs : x*(M+1)≤k*(M+1) := Nat.mul_le_mul_right _ owners
  nlinarith only [edges,part,congrArg (fun a : ℕ => 2*P*a) part,lhs,rhs,Nat.zero_le M]

#print axioms row_bound
#print axioms charge
#print axioms cancel

end Erdos132.WeightedOldEdges