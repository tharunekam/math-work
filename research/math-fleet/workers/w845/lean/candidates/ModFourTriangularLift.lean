import Mathlib

namespace MathFleet.W845.ModFour

private def representative (x : ℤ) : ℤ := if x % 4 = 1 then 1 else -1

private theorem representative_sign (x : ℤ) :
    representative x = 1 ∨ representative x = -1 := by
  unfold representative
  split <;> simp

private theorem representative_spec (x : ℤ) (hx : x % 2 = 1) :
    representative x ≡ x [ZMOD 4] := by
  unfold representative Int.ModEq
  split <;> omega

private theorem sign_unique {x y : ℤ} (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) (h : x ≡ y [ZMOD 4]) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    norm_num [Int.ModEq] at *

private theorem sum_mod_two {ι : Type*} [Fintype ι] (f g : ι → ℤ)
    (h : ∀ i, f i ≡ g i [ZMOD 2]) :
    (∑ i, f i) ≡ (∑ i, g i) [ZMOD 2] := by
  classical
  have aux (s : Finset ι) : (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD 2] := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i).add ih
  exact aux Finset.univ

private def liftRow (q c : ℕ → ℤ) (n : ℕ) : ℤ :=
  representative (c n - ∑ i : Fin n, liftRow q c i.val * q (n-i.val))
termination_by n
decreasing_by exact i.isLt

/-- A unit-constant triangular convolution has a unique signed lift modulo four
whenever its prescribed coefficients have the parity of the all-plus input.
The displayed sum omits the diagonal, whose coefficient is one. -/
theorem unique_signed_lift (q c : ℕ → ℤ)
    (hpar : ∀ n, (c n - ∑ i : Fin n, q (n-i.val)) % 2 = 1) :
    ∃! a : ℕ → ℤ, (∀ n, a n = 1 ∨ a n = -1) ∧
      ∀ n, (a n + ∑ i : Fin n, a i.val * q (n-i.val)) ≡ c n [ZMOD 4] := by
  have hs (n : ℕ) : liftRow q c n = 1 ∨ liftRow q c n = -1 := by
    rw [liftRow]
    exact representative_sign _
  have hsol (n : ℕ) :
      (liftRow q c n + ∑ i : Fin n, liftRow q c i.val * q (n-i.val)) ≡ c n [ZMOD 4] := by
    let s : ℤ := ∑ i : Fin n, liftRow q c i.val * q (n-i.val)
    have hsum : s ≡ (∑ i : Fin n, q (n-i.val)) [ZMOD 2] := by
      apply sum_mod_two
      intro i
      have bit : liftRow q c i.val ≡ 1 [ZMOD 2] := by
        rcases hs i.val with h | h <;> rw [h] <;> decide
      simpa only [one_mul] using bit.mul_right (q (n-i.val))
    have hr : (c n - s) % 2 = 1 := (hsum.sub_left (c n)).eq.trans (hpar n)
    change liftRow q c n + s ≡ c n [ZMOD 4]
    have hrow : liftRow q c n = representative (c n-s) := by
      rw [liftRow]
    rw [hrow]
    simpa only [sub_add_cancel] using (representative_spec (c n - s) hr).add_right s
  refine ⟨liftRow q c, ⟨hs, hsol⟩, ?_⟩
  intro a ha
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he : (∑ i : Fin n, a i.val * q (n-i.val)) =
        ∑ i : Fin n, liftRow q c i.val * q (n-i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [ih i.val i.isLt]
    have h := ha.2 n
    rw [he] at h
    exact sign_unique (ha.1 n) (hs n) (Int.ModEq.add_right_cancel' _ (h.trans (hsol n).symm))

end MathFleet.W845.ModFour
