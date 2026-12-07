import Mathlib.Data.Nat.Basic

namespace Erdos77PascalModel

/-- The surplus above 1+ab of a Pascal upper-bound array satisfies this
inequality. The denominator permits mixtures of different arrays. -/
def SurplusPascal (den : ℕ) (E : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b, E (a+1) (b+1)≤E a (b+1)+E (a+1) b+den*(a*b)

/-- Copy a fixed range of rows from E, after delaying the second coordinate.
The unused baseline slack grows with the original, undelayed coordinate. -/
theorem delay_clip_surplus (E : ℕ → ℕ → ℕ) (den s T : ℕ) (pas : SurplusPascal den E)
    (edge : ∀ a,E a 0=0) :
    SurplusPascal den (fun a b => E (min a s) (b-T)) := by
  intro a b
  change E (min (a+1) s) (b+1-T)≤
    E (min a s) (b+1-T)+E (min (a+1) s) (b-T)+den*(a*b)
  by_cases inside : a<s
  · rw [Nat.min_eq_left (by omega : a+1≤s),Nat.min_eq_left (by omega : a≤s)]
    by_cases later : T≤b
    · rw [show b+1-T=b-T+1 by omega]
      exact Nat.le_trans (pas a (b-T))
        (Nat.add_le_add_left (Nat.mul_le_mul_left den (Nat.mul_le_mul_left a (Nat.sub_le b T))) _)
    · rw [show b+1-T=0 by omega,edge]
      exact Nat.zero_le _
  · rw [Nat.min_eq_right (by omega : s≤a+1),Nat.min_eq_right (by omega : s≤a)]
    omega

/-- Dimming the surplus by p/q preserves the common-denominator inequality. -/
theorem dim_surplus (E : ℕ → ℕ → ℕ) (p q : ℕ) (small : p≤q)
    (pas : SurplusPascal 1 E) : SurplusPascal q (fun a b => p*E a b) := by
  intro a b
  have h := Nat.mul_le_mul_left p (pas a b)
  simp only [Nat.one_mul,Nat.mul_add] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right (a*b) small) _)

/-- Finite maxima preserve the surplus inequality used to combine exact
rows, delayed rows and the oscillating kernel. -/
theorem max_surplus (den : ℕ) (E F : ℕ → ℕ → ℕ)
    (left : SurplusPascal den E) (right : SurplusPascal den F) :
    SurplusPascal den (fun a b => max (E a b) (F a b)) := by
  intro a b
  apply max_le
  · exact Nat.le_trans (left a b) (Nat.add_le_add_right
      (Nat.add_le_add (le_max_left _ _) (le_max_left _ _)) _)
  · exact Nat.le_trans (right a b) (Nat.add_le_add_right
      (Nat.add_le_add (le_max_right _ _) (le_max_right _ _)) _)

end Erdos77PascalModel

#print axioms Erdos77PascalModel.delay_clip_surplus
#print axioms Erdos77PascalModel.dim_surplus
#print axioms Erdos77PascalModel.max_surplus
