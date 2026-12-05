import Mathlib

/-! # Reducing bounded pair tests to two-valued tests -/

namespace W390SignTests

variable {Ω X Y Z : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype Z]

def signValued {U : Type*} (f : U → ℝ) : Prop := ∀ u, f u = 1 ∨ f u = -1

/-- A linear statistic cannot decrease when each coordinate is replaced by the sign
of its summed coefficient. The coordinate map need not be injective. -/
theorem round_one (u : Ω → X) (K : Ω → ℝ) (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ g : X → ℝ, signValued g ∧ ∑ a, f (u a) * K a ≤ ∑ a, g (u a) * K a := by
  classical
  let coeff (x : X) := ∑ a : Ω, if x = u a then K a else 0
  let g (x : X) : ℝ := if 0 ≤ coeff x then 1 else -1
  have group (p : X → ℝ) :
      (∑ x : X, p x * coeff x) = ∑ a : Ω, p (u a) * K a := by
    calc
      (∑ x : X, p x * coeff x) =
          ∑ x : X, ∑ a : Ω, if x = u a then p x * K a else 0 := by
        simp only [coeff, Finset.mul_sum, mul_ite, mul_zero]
      _ = ∑ a : Ω, ∑ x : X, if x = u a then p x * K a else 0 := Finset.sum_comm
      _ = _ := by simp
  refine ⟨g, ?_, ?_⟩
  · intro x
    by_cases h : 0 ≤ coeff x <;> simp [g, h]
  · rw [← group f, ← group g]
    apply Finset.sum_le_sum
    intro x _
    by_cases h : 0 ≤ coeff x
    · simpa only [g, if_pos h] using mul_le_mul_of_nonneg_right (abs_le.mp (hf x)).2 h
    · simpa only [g, if_neg h] using
        mul_le_mul_of_nonpos_right (abs_le.mp (hf x)).1 (le_of_not_ge h)

def trilinear (u : Ω → X) (v : Ω → Y) (w : Ω → Z) (R : Ω → ℝ)
    (A : X → ℝ) (B : Y → ℝ) (C : Z → ℝ) : ℝ :=
  ∑ a : Ω, A (u a) * B (v a) * C (w a) * R a

/-- The linear maximization may be performed successively in each of the three
pair coordinates, keeping the other two functions fixed during each maximization. -/
theorem round_three (u : Ω → X) (v : Ω → Y) (w : Ω → Z) (R : Ω → ℝ)
    (A : X → ℝ) (B : Y → ℝ) (C : Z → ℝ)
    (hA : ∀ x, |A x| ≤ 1) (hB : ∀ y, |B y| ≤ 1) (hC : ∀ z, |C z| ≤ 1) :
    ∃ A' B' C', signValued A' ∧ signValued B' ∧ signValued C' ∧
      trilinear u v w R A B C ≤ trilinear u v w R A' B' C' := by
  obtain ⟨A', ha, sa⟩ := round_one u (fun a => B (v a) * C (w a) * R a) A hA
  obtain ⟨B', hb, sb⟩ := round_one v (fun a => A' (u a) * C (w a) * R a) B hB
  obtain ⟨C', hc, sc⟩ := round_one w (fun a => A' (u a) * B' (v a) * R a) C hC
  refine ⟨A', B', C', ha, hb, hc, ?_⟩
  calc
    trilinear u v w R A B C ≤ trilinear u v w R A' B C := by
      simpa only [trilinear, mul_comm, mul_left_comm, mul_assoc] using sa
    _ ≤ trilinear u v w R A' B' C := by
      simpa only [trilinear, mul_comm, mul_left_comm, mul_assoc] using sb
    _ ≤ trilinear u v w R A' B' C' := by
      simpa only [trilinear, mul_comm, mul_left_comm, mul_assoc] using sc

/-- A bound on all sign tests implies the same absolute bound on every bounded real
test. Thus one weak-regularity refinement adds only one bit per pair coordinate. -/
theorem bound_of_sign_tests (u : Ω → X) (v : Ω → Y) (w : Ω → Z) (R : Ω → ℝ) (b : ℝ)
    (hs : ∀ A B C, signValued A → signValued B → signValued C →
      |trilinear u v w R A B C| ≤ b)
    (A : X → ℝ) (B : Y → ℝ) (C : Z → ℝ)
    (hA : ∀ x, |A x| ≤ 1) (hB : ∀ y, |B y| ≤ 1) (hC : ∀ z, |C z| ≤ 1) :
    |trilinear u v w R A B C| ≤ b := by
  have upper (P : X → ℝ) (hp : ∀ x, |P x| ≤ 1) : trilinear u v w R P B C ≤ b := by
    obtain ⟨A', B', C', ha, hb, hc, h⟩ := round_three u v w R P B C hp hB hC
    exact h.trans ((abs_le.mp (hs A' B' C' ha hb hc)).2)
  have negA := upper (fun x => -A x) (fun x => by simpa using hA x)
  have hneg : trilinear u v w R (fun x => -A x) B C = -trilinear u v w R A B C := by
    simp [trilinear, Finset.sum_neg_distrib]
  rw [hneg] at negA
  exact abs_le.mpr ⟨by linarith, upper A hA⟩

end W390SignTests
