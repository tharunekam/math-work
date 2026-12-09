import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

open Polynomial Submodule

namespace BealCM

section
variable {R : Type*} [CommRing R]

/-- A map gaining one power of a principal ideal at each application has a unique
fixed point in the complete separated ring. No metric or monicity assumption is needed. -/
theorem principal_adic_fixed_point (d : R)
    [IsAdicComplete (Ideal.span ({d} : Set R)) R]
    (F : R → R) (contract : ∀ n x y, d^n ∣ x-y → d^(n+1) ∣ F x-F y) :
    ∃! s : R, F s = s := by
  let I : Ideal R := Ideal.span {d}
  have mod_iff (n : ℕ) (x y : R) :
      x ≡ y [SMOD (I^n • ⊤ : Submodule R R)] ↔ d^n ∣ x-y := by
    simp only [← Ideal.one_eq_top, smul_eq_mul, mul_one, SModEq.sub_mem, I,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  let seq : ℕ → R := Nat.rec 0 (fun _ x => F x)
  have step : ∀ n, d^n ∣ seq n - seq (n+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact contract n (seq n) (seq (n+1)) ih
  have hc : AdicCompletion.IsAdicCauchy I R seq :=
    (AdicCompletion.isAdicCauchy_iff I R seq).2 (fun n => (mod_iff n _ _).2 (step n))
  obtain ⟨s,hs⟩ := IsPrecomplete.prec' (I := I) (M := R) seq hc
  have hfix : F s = s := by
    apply (IsHausdorff.eq_iff_smodEq (I := I)).2
    intro n
    apply (mod_iff n _ _).2
    cases n with
    | zero => simp
    | succ n =>
      have h₁ := (mod_iff (n+1) _ _).1 (hs (n+1))
      have h₂ := contract n (seq n) s ((mod_iff n _ _).1 (hs n))
      change d^(n+1) ∣ seq (n+1)-F s at h₂
      convert dvd_sub h₁ h₂ using 1 <;> ring
  refine ⟨s,hfix,?_⟩
  intro x hx
  apply (IsHausdorff.eq_iff_smodEq (I := I)).2
  intro n
  apply (mod_iff n _ _).2
  induction n with
  | zero => simp
  | succ n ih => simpa only [hx,hfix] using contract n x s ih

/-- Lift a simple linear reduction c+uT modulo d. The polynomial in the error term
may have any degree, in particular a nonunit leading coefficient. -/
theorem root_of_linear_reduction (d c : R) (u : Rˣ) (H : R[X])
    [IsAdicComplete (Ideal.span ({d} : Set R)) R] :
    ∃ s : R, c+(u:R)*s+d*H.eval s=0 := by
  let F (x : R) := -((↑(u⁻¹) : R)*(c+d*H.eval x))
  have hcontract : ∀ n x y, d^n ∣ x-y → d^(n+1) ∣ F x-F y := by
    intro n x y hxy
    obtain ⟨z,hz⟩ := hxy
    obtain ⟨v,hv⟩ := sub_dvd_eval_sub x y H
    have hd : H.eval x-H.eval y=d^n*(z*v) := by rw [hv,hz]; ring
    refine ⟨-(↑(u⁻¹) : R)*(z*v), ?_⟩
    dsimp [F]
    rw [pow_succ]
    linear_combination -(↑(u⁻¹) : R)*d*hd
  obtain ⟨s,hs,_⟩ := principal_adic_fixed_point d F hcontract
  refine ⟨s,?_⟩
  have hu := congrArg (fun t : R => (u:R)*t) hs
  change (u:R)*(-((↑(u⁻¹) : R)*(c+d*H.eval s)))=(u:R)*s at hu
  have inv : (u:R)*(-((↑(u⁻¹) : R)*(c+d*H.eval s)))= -(c+d*H.eval s) := by
    rw [mul_neg,← mul_assoc]
    simp
  rw [inv] at hu
  linear_combination -hu

private noncomputable def clusteredError (k b : R) : R[X] :=
    C (k^2) + C (6*k*b^2)*X + C (3*b^4+30*k*b)*X^2 +
    C (20*b^3+50*k)*X^3 + C (75*b^2)*X^4 + C (150*b)*X^5 + C 125*X^6

/-- A genuine root of the Frey sextic near each unit Kummer radical. This
works in arbitrary 5-adically complete coefficient rings, including finite
extensions in which the radical has already been adjoined. -/
theorem frey_root_near_kummer (k a b : R) (hpow : b^5=a) (ha : IsUnit a)
    [IsAdicComplete (Ideal.span ({5} : Set R)) R] :
    ∃ r : R, (5:R) ∣ r-b ∧ r^6+50*k*r^3-a*r+125*k^2=0 ∧
      (25:R) ∣ r^5-a := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨s,hs⟩ := root_of_linear_reduction (5:R) (2*k*b^3) u (clusteredError k b)
  rw [hu,←hpow] at hs
  simp [clusteredError] at hs
  refine ⟨b+5*s,⟨s,by ring⟩,?_,?_⟩
  · rw [←hpow]
    linear_combination 25*hs
  · rw [←hpow]
    refine ⟨b^4*s+10*b^3*s^2+50*b^2*s^3+125*b*s^4+125*s^5,?_⟩
    ring

end
#print axioms principal_adic_fixed_point
#print axioms root_of_linear_reduction
#print axioms frey_root_near_kummer
end BealCM
