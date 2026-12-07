import Mathlib

namespace Erdos132.DiamondPhysical
open Finset
open scoped ComplexConjugate Classical

noncomputable def diamond (A B C E H x y : ℂ) := A+B*x+C/x+E*y+H/y

private theorem unit_conj {x : ℂ} (unit : ‖x‖=1) : conj x=x⁻¹ := by
  rw [Complex.inv_def,Complex.normSq_eq_norm_sq,unit]
  norm_num

theorem square (p x : ℂ) (unit : ‖x‖=1) :
    (((dist p x)^2 : ℝ) : ℂ)=1+p*conj p-p/x-conj p*x := by
  have nz : x≠0 := by
    intro eq
    rw [eq,norm_zero] at unit
    exact zero_ne_one unit
  calc
    _=(p-x)*conj (p-x) := by rw [dist_eq_norm,Complex.sq_norm,Complex.mul_conj]
    _=(p-x)*(conj p-x⁻¹) := by rw [map_sub,unit_conj unit]
    _=p*conj p-p*x⁻¹-x*conj p+x*x⁻¹ := by ring
    _=_ := by rw [mul_inv_cancel₀ nz,div_eq_mul_inv]; ring

theorem equality_iff {p q x y : ℂ} (xu : ‖x‖=1) (yu : ‖y‖=1) :
    dist p x=dist q y ↔ diamond (p*conj p-q*conj q) (-conj p) (-p) (conj q) q x y=0 := by
  constructor
  · intro eq
    have e := congrArg (fun t : ℝ => ((t^2 : ℝ) : ℂ)) eq
    change (((dist p x)^2 : ℝ) : ℂ)=(((dist q y)^2 : ℝ) : ℂ) at e
    rw [square p x xu,square q y yu] at e
    unfold diamond
    linear_combination e
  · intro zero
    unfold diamond at zero
    have eq : (((dist p x)^2 : ℝ) : ℂ)=(((dist q y)^2 : ℝ) : ℂ) := by
      rw [square p x xu,square q y yu]
      linear_combination zero
    have realEq := Complex.ofReal_injective eq
    nlinarith only [realEq,dist_nonneg p x,dist_nonneg q y]

/-- Any finite universal bound on inhomogeneous diamond zeros transfers
to actual ordered spoke coincidences, with all five coefficient nonzero
conditions proved from the physical observer hypotheses. -/
theorem ordered_bound (S : Finset (ℂ×ℂ)) (p q : ℂ) (pn : p≠0) (qn : q≠0)
    (unequal : ‖p‖≠‖q‖) (units : ∀e∈S,‖e.1‖=1 ∧ ‖e.2‖=1) (N : ℕ)
    (zeros : ∀A B C E H : ℂ,A≠0 → B≠0 → C≠0 → E≠0 → H≠0 →
      (S.filter (fun e => diamond A B C E H e.1 e.2=0)).card≤N) :
    (S.filter (fun e => dist p e.1=dist q e.2)).card≤N := by
  classical
  have constant : p*conj p-q*conj q≠0 := by
    intro zero
    have h := sub_eq_zero.mp zero
    rw [Complex.mul_conj,Complex.mul_conj] at h
    have realEq := Complex.ofReal_injective h
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at realEq
    apply unequal
    nlinarith only [realEq,norm_nonneg p,norm_nonneg q]
  have nonzero (v : ℂ) (hv : v≠0) : conj v≠0 := by
    intro h
    exact hv ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))
  apply le_trans _ (zeros _ _ _ _ _ constant (neg_ne_zero.mpr (nonzero p pn))
    (neg_ne_zero.mpr pn) (nonzero q qn) qn)
  apply card_le_card
  intro e he
  obtain ⟨inside,hit⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨inside,(equality_iff (units e inside).1 (units e inside).2).mp hit⟩

/-- Equality with an old chord rewrites to a nonconstant Laurent trace
on the actual regular-polygon site. -/
theorem old_trace {p x y : ℂ} (xu : ‖x‖=1) (yu : ‖y‖=1) (same : dist p x=dist 1 y) :
    y+y⁻¹=(1-p*conj p)+conj p*x+p/x := by
  have e := (equality_iff xu yu).mp same
  simp only [diamond,map_one,mul_one,one_mul,one_div] at e
  linear_combination e

theorem shifted {p : ℂ} (nonunit : ‖p‖≠1) : 1-p*conj p≠0 := by
  intro zero
  have realPart := sub_eq_zero.mp zero
  rw [Complex.mul_conj] at realPart
  have rn : (1 : ℝ)=Complex.normSq p := Complex.ofReal_injective realPart
  rw [Complex.normSq_eq_norm_sq] at rn
  apply nonunit
  nlinarith only [rn,norm_nonneg p]

end Erdos132.DiamondPhysical
#print axioms Erdos132.DiamondPhysical.square
#print axioms Erdos132.DiamondPhysical.equality_iff
#print axioms Erdos132.DiamondPhysical.ordered_bound
#print axioms Erdos132.DiamondPhysical.old_trace
#print axioms Erdos132.DiamondPhysical.shifted
