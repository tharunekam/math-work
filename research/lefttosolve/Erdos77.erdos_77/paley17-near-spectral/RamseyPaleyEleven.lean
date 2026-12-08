import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

namespace Erdos77PaleyEleven

/-- Nonzero coordinate supports on an odd Boolean cube. Every interpolation
corner chooses all forced positive sites and a subset of the available sites. -/
theorem support_gap {ι : Type*} [DecidableEq ι] (U A B : Finset ι) (t : ℕ)
    (size : U.card = 2*t+1) (subB : B ⊆ U) (coverage : U \ B ⊆ A)
    (gap : ∀ S : Finset ι, U \ B ⊆ S → S ⊆ A → S.card=t ∨ S.card=t+1 → False) :
    A.card < t ∨ B.card < t := by
  by_cases small : A.card < t
  · exact Or.inl small
  right
  by_contra big
  have count := Finset.card_sdiff_add_card_eq_card subB
  by_cases below : (U \ B).card ≤ t
  · obtain ⟨S, h₁, h₂, h₃⟩ := Finset.exists_subsuperset_card_eq coverage below
      (show t ≤ A.card by omega)
    exact gap S h₁ h₂ (Or.inl h₃)
  · have h : (U \ B).card = t+1 := by omega
    exact gap (U \ B) (fun _ hi => hi) coverage (Or.inr h)

theorem four_global_exceptions (s : ℕ) (h : 7*s ≤ 17*2) : s ≤ 4 := by omega

/-- This is the kernel identity used once the rows of the spectral projection
are independent on the support of the diagonal change. It also applies to
any perturbation on whose image the left annihilator acts injectively. -/
theorem kernel_change {K n m : Type*} [Ring K] [Fintype n]
    (U D : Matrix n n K) (L : Matrix m n K) (kill : L*U = 0)
    (detect : ∀ x : n → K, L.mulVec (D.mulVec x) = 0 → D.mulVec x = 0)
    (x : n → K) :
    (U+D).mulVec x = 0 ↔ U.mulVec x = 0 ∧ D.mulVec x = 0 := by
  rw [Matrix.add_mulVec]
  constructor
  · intro h
    have z := congrArg L.mulVec h
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec x L U, kill, Matrix.zero_mulVec,
      zero_add, Matrix.mulVec_zero] at z
    have hd := detect x z
    rw [hd, add_zero] at h
    exact ⟨h,hd⟩
  · rintro ⟨hu,hd⟩
    rw [hu,hd,add_zero]

end Erdos77PaleyEleven

#print axioms Erdos77PaleyEleven.support_gap
#print axioms Erdos77PaleyEleven.four_global_exceptions
#print axioms Erdos77PaleyEleven.kernel_change
