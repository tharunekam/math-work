import Mathlib

namespace Erdos552

open scoped BigOperators

/-- A nonnegative surplus cannot have a coordinate at least two when every
    ordinary neighbor of such a vertex must use one unit of the total budget. -/
theorem shifted_surplus_binary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (neigh : ι → Finset ι) (O : Finset ι) (z : ι → ℕ) (q t S : ℕ)
    (hsym : ∀ v w, w ∈ neigh v → v ∈ neigh w)
    (hloop : ∀ v, v ∉ neigh v)
    (hsum : ∑ v, z v = S) (hsmall : S + t < q)
    (hcard : ∀ v, q ≤ t + z v + (neigh v ∩ O).card)
    (hrow : ∀ w ∈ O, ∑ v ∈ neigh w, z v ≤ 1 + (t+1)*z w) :
    ∀ v, z v ≤ 1 := by
  intro v
  by_contra hv
  have hv2 : 2 ≤ z v := by omega
  let X := neigh v ∩ O
  have hpos : ∀ w ∈ X, 1 ≤ z w := by
    intro w hw
    have hw' := Finset.mem_inter.mp hw
    have h₁ : z v ≤ ∑ u ∈ neigh w, z u :=
      Finset.single_le_sum (fun u _ => Nat.zero_le (z u)) (hsym v w hw'.1)
    have h₂ := hrow w hw'.2
    by_contra hzero
    have hz : z w = 0 := by omega
    rw [hz, Nat.mul_zero, Nat.add_zero] at h₂
    omega
  have hcount : X.card ≤ ∑ w ∈ X, z w := by
    calc
      X.card = ∑ _w ∈ X, (1 : ℕ) := by simp
      _ ≤ ∑ w ∈ X, z w := Finset.sum_le_sum (fun w hw => hpos w hw)
  have hvX : v ∉ X := by
    intro h
    exact hloop v (Finset.mem_inter.mp h).1
  have hbudget : ∑ w ∈ insert v X, z w ≤ ∑ w, z w := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro w _ _
    exact Nat.zero_le (z w)
  rw [Finset.sum_insert hvX, hsum] at hbudget
  have hc : q ≤ t + z v + X.card := hcard v
  omega

/-- Substitution of the first admissible low-degree class size into both ledgers. -/
theorem shifted_surplus_polynomials (q t : ℤ) :
    let N := q^2+q+1-t
    let c := (t+1)*(q-t)+1
    let S := (q+t+1)*c-(t+1)*N
    let F := c*(c-1)-(2*t+1)*S-t*(t+1)*(N-c)-t*(N-2*c)
    S = q-t^2*(t+1) ∧ F = S^2+t*(t-1)*(t+2)*S := by
  dsimp
  constructor <;> ring

/-- Binary surplus upgrades the prior private-pair lower bound. -/
theorem shifted_surplus_pair_lower (S D t T F e p : ℤ)
    (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hF : F = S^2+D*S) (he : 2*e = F+2*t*T-S) (hp : e ≤ 2*S+p) :
    S^2+(D-5)*S ≤ 2*p := by
  nlinarith [mul_nonneg ht hT]

/-- At q>=24, half-q surplus already contradicts the private-pair bound. -/
theorem shifted_surplus_threshold (q t S U : ℝ)
    (hq : 24 ≤ q) (ht : 2 ≤ t) (hS : q ≤ 2*S) (hU : S^2 ≤ U) :
    (q-2)*(q^2+q+1-t) < U^2+(t-3)*U := by
  have hs0 : 0 ≤ S := by linarith
  have hu0 : 0 ≤ U := (sq_nonneg S).trans hU
  have hfour : q^2 ≤ 4*U := by
    have h := mul_nonneg (sub_nonneg.mpr hS) (show 0 ≤ 2*S+q by linarith)
    nlinarith
  have hq2 : 24*q ≤ q^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q by linarith)
    nlinarith
  have hsix : 6*q ≤ U := by linarith
  have hfive : 5*q ≤ U-1 := by linarith
  have hp1 := mul_le_mul_of_nonneg_right hfour (show 0 ≤ U-1 by linarith)
  have hp2 := mul_le_mul_of_nonneg_right hfive (sq_nonneg q)
  have hcub : 0 < q^3 := by positivity
  have hbig : q^3 < U*(U-1) := by nlinarith only [hp1,hp2,hcub]
  have hleft : (q-2)*(q^2+q+1-t) < q^3 := by
    have h := mul_le_mul_of_nonneg_left (show q^2+q+1-t ≤ q^2+q-1 by linarith)
      (show 0 ≤ q-2 by linarith)
    nlinarith [sq_nonneg q]
  have hright : U*(U-1) ≤ U^2+(t-3)*U := by
    nlinarith [mul_nonneg (show 0 ≤ t-2 by linarith) hu0]
  exact hleft.trans (hbig.trans_le hright)

end Erdos552

#print axioms Erdos552.shifted_surplus_binary
#print axioms Erdos552.shifted_surplus_polynomials
#print axioms Erdos552.shifted_surplus_pair_lower
#print axioms Erdos552.shifted_surplus_threshold
