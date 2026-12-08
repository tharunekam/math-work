import GramConsequenceTrace
import ReflectedSparseSoundness
import Mathlib.Tactic.NormNum

namespace Erdos132.GramConsequence
open Erdos132.ReflectedSparse

private theorem read_zero (x : Nat → ℝ) (pool : List Poly)
    (h : ∀ p ∈ pool, eval x p = 0) (i : Nat) : eval x (read i pool) = 0 := by
  induction pool generalizing i with
  | nil => cases i <;> rfl
  | cons p ps ih =>
    cases i with
    | zero => exact h p (.head _)
    | succ j => exact ih (fun q hq => h q (.tail _ hq)) j

private theorem combination_zero (x : Nat → ℝ) (pool : List Poly)
    (h : ∀ p ∈ pool, eval x p = 0) (ts : List (Nat × Poly)) :
    eval x (combination pool ts) = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨i,w⟩ := t
    rw [combination,eval_add,eval_mul,read_zero x pool h i,ih,mul_zero,add_zero]

private theorem product_nonzero (x : Nat → ℝ) (ts : List Poly)
    (h : ∀ p ∈ ts, eval x p ≠ 0) : eval x (factorProduct ts) ≠ 0 := by
  induction ts with
  | nil => simp [factorProduct,eval_constant]
  | cons p ps ih =>
    rw [factorProduct,eval_mul]
    exact mul_ne_zero (h p (.head _)) (ih (fun q hq => h q (.tail _ hq)))

theorem row_zero (x : Nat → ℝ) (allowed pool : List Poly) (r : Row)
    (nonzero : ∀ p ∈ allowed, eval x p ≠ 0) (vanish : ∀ p ∈ pool, eval x p = 0)
    (good : rowValid allowed pool r = true) : eval x r.result = 0 := by
  obtain ⟨ha,hid⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨hs,hf⟩ := Bool.and_eq_true_iff.mp ha
  have scale : r.scale ≠ 0 := of_decide_eq_true hs
  have weight : (r.scale : ℝ) ≠ 0 := by exact_mod_cast scale
  have prod := product_nonzero x r.factors (fun p hp =>
    nonzero p (of_decide_eq_true (List.all_eq_true.mp hf p hp)))
  have eq := equal_of_checked x hid
  rw [eval_mul,eval_constant,eval_mul,combination_zero x pool vanish] at eq
  exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left weight)).resolve_left prod

/-- Every returned relation holds for every real specialization on which the
input polynomials vanish and the allowed factors are nonzero. -/
theorem sound (x : Nat → ℝ) (allowed : List Poly)
    (nonzero : ∀ p ∈ allowed, eval x p ≠ 0) (pool : List Poly) (rows : List Row)
    (vanish : ∀ p ∈ pool, eval x p = 0) (good : checked allowed pool rows = true) :
    ∀ p ∈ finalPool pool rows, eval x p = 0 := by
  induction rows generalizing pool with
  | nil => exact vanish
  | cons row rows ih =>
    obtain ⟨current,tail⟩ := Bool.and_eq_true_iff.mp good
    apply ih (row.result :: pool) _ tail
    intro p hp
    rcases List.mem_cons.mp hp with h | h
    · rw [h]
      exact row_zero x allowed pool row nonzero vanish current
    · exact vanish p h

end Erdos132.GramConsequence
#print axioms Erdos132.GramConsequence.sound
