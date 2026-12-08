import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos132.ThreeProjectionLevels

noncomputable def mean (b : Fin 3 → ℝ) : ℝ := (∑ i, b i) / 3

def spoke (N r b : ℝ) : ℝ := 1 + N*r^2 - 2*r*b

noncomputable def energy (b : Fin 3 → ℝ) : ℝ := ∑ i, (b i - mean b)^2

theorem sum_spokes (b : Fin 3 → ℝ) (N r : ℝ) :
    (∑ i, spoke N r (b i)) = 3 * spoke N r (mean b) := by
  simp [Fin.sum_univ_succ, mean, spoke]
  ring

theorem centered_spokes (b : Fin 3 → ℝ) (N r : ℝ) :
    (∑ i, (spoke N r (b i) - spoke N r (mean b))^2) = 4*r^2*energy b := by
  simp [Fin.sum_univ_succ, spoke, energy]
  ring

/-- Two different observers on one line with exactly the same three squared
spokes have opposite signed coordinates and a reflection-invariant projection set. -/
theorem equal_profiles {b : Fin 3 → ℝ} {N r s : ℝ}
    (nonconstant : energy b ≠ 0) (different : r ≠ s) (e : Equiv.Perm (Fin 3))
    (h : ∀ i, spoke N r (b i) = spoke N s (b (e i))) :
    s = -r ∧ ∀ i, b (e i) = -b i := by
  have hs := Fintype.sum_equiv e (fun i => spoke N r (b i)) (fun i => spoke N s (b i)) h
  rw [sum_spokes, sum_spokes] at hs
  have hm : spoke N r (mean b) = spoke N s (mean b) := by linarith
  have ht : (∑ i, (spoke N r (b i) - spoke N r (mean b))^2) =
      ∑ i, (spoke N s (b i) - spoke N s (mean b))^2 :=
    Fintype.sum_equiv e _ _ (fun i => by rw [h i, hm])
  rw [centered_spokes, centered_spokes] at ht
  have hz : ((r-s)*(r+s))*energy b = 0 := by linear_combination ht / 4
  have hsign := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right nonconstant)).resolve_left
    (sub_ne_zero.mpr different)
  have opp : s = -r := by linarith
  have hr : r ≠ 0 := by intro H; exact different (by linarith)
  refine ⟨opp, ?_⟩
  intro i
  have hi := h i
  rw [opp] at hi
  unfold spoke at hi
  have z : r * (b (e i) + b i) = 0 := by linear_combination -hi / 2
  have hc := (mul_eq_zero.mp z).resolve_left hr
  linarith

/-- An off-circle algebraic reference fixes the signed coordinate of an
observer on a known line when it matches the distance to a unit pin. -/
theorem matched_reference {r u v x y a b : ℝ} (pin : a^2+b^2=1)
    (outside : x^2+y^2 ≠ 1)
    (h : (r*u-x)^2+(r*v-y)^2 = (r*u-a)^2+(r*v-b)^2) :
    2*(u*(a-x)+v*(b-y)) ≠ 0 ∧
      r = (1-(x^2+y^2))/(2*(u*(a-x)+v*(b-y))) := by
  have L : r*(2*(u*(a-x)+v*(b-y))) = 1-(x^2+y^2) := by
    linear_combination h + pin
  have D : 2*(u*(a-x)+v*(b-y)) ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at L
    exact outside (by linarith)
  exact ⟨D,(eq_div_iff D).2 L⟩

#print axioms sum_spokes
#print axioms centered_spokes
#print axioms equal_profiles
#print axioms matched_reference
end Erdos132.ThreeProjectionLevels
