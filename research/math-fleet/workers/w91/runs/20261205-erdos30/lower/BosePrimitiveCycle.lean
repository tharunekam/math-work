import BoseQuarticBridge
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

namespace W91.BosePrimitiveCycle

open Polynomial W91.BoseQuarticBridge

noncomputable section

variable {E : Type*} [Field E]

private def directions (w : E) (n : ℕ) : Polynomial E :=
  ∏ j ∈ Finset.range n, (1+C (w^j)*X)

private theorem directions_degree (w : E) (n : ℕ) :
    (directions w n).natDegree≤n := by
  induction n with
  | zero => simp [directions]
  | succ n ih =>
    rw [show directions w (n+1)=directions w n*(1+C (w^n)*X) by
      simp only [directions,Finset.prod_range_succ]]
    have h : (1+C (w^n)*X).natDegree≤1 := by compute_degree
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih h)

set_option maxHeartbeats 800000 in
/-- The cyclic shift of directions is scaling the indeterminate by w.
Primitivity forces every nonconstant coefficient below n to vanish. -/
theorem primitive_cycle_binomial (w : E) (n : ℕ) (hn : 0 < n) (hw : IsPrimitiveRoot w n) :
    ∃ c : E, (∏ j ∈ Finset.range n, (1+C (w^j)*X : Polynomial E)) = 1-C c*X^n := by
  let f (j : ℕ) : Polynomial E := 1+C (w^j)*X
  have hshift : (∏ j ∈ Finset.range n, f (j+1))=∏ j ∈ Finset.range n, f j := by
    have he : f n=f 0 := by
      change 1+C (w^n)*X=1+C (w^0)*X
      rw [hw.pow_eq_one,pow_zero]
    cases n with
    | zero => rfl
    | succ k =>
      rw [Finset.prod_range_succ (fun j => f (j+1)) k,Finset.prod_range_succ' f k,he]
  have hinv : (directions w n).comp (C w*X)=directions w n := by
    change (∏ j ∈ Finset.range n, f j).comp (C w*X)=∏ j ∈ Finset.range n, f j
    rw [prod_comp,← hshift]
    apply Finset.prod_congr rfl
    intro j _
    simp [f,pow_succ,mul_assoc]
  have hc0 : (directions w n).coeff 0=1 := by
    rw [coeff_zero_eq_eval_zero]
    simp [directions,eval_prod]
  have h1 (k : ℕ) (hk : 0 < k) : (1 : Polynomial E).coeff k=0 :=
    coeff_eq_zero_of_natDegree_lt (by simpa using hk)
  refine ⟨-(directions w n).coeff n,?_⟩
  change directions w n=_
  ext i
  by_cases h0 : i=0
  · subst i
    simp [hc0,Ne.symm hn.ne']
  by_cases he : i=n
  · subst i
    simp [h1 n hn]
  have hc : (directions w n).coeff i=0 := by
    by_cases hi : n < i
    · exact coeff_eq_zero_of_natDegree_lt ((directions_degree w n).trans_lt hi)
    have hpow : w^i≠1 := by
      intro h
      have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (hw.dvd_of_pow_eq_one i h)
      omega
    have hp := congrArg (fun P : Polynomial E => P.coeff i) hinv
    change ((directions w n).comp (C w*X)).coeff i=(directions w n).coeff i at hp
    rw [comp_C_mul_X_coeff] at hp
    exact (mul_eq_zero.mp (show (directions w n).coeff i*(w^i-1)=0 by linear_combination hp)).resolve_right
      (sub_ne_zero.mpr hpow)
  simp [hc,he,h1 i (Nat.pos_of_ne_zero h0)]

/-- A generator of the unit group, expressed as cyclic phase 1, is an
actual primitive root of its prescribed group order. -/
theorem primitive_phase {M : ℕ} [NeZero M] (e : ZMod M ≃+ Additive Eˣ) :
    IsPrimitiveRoot (phase e 1) M := by
  have hz : phase e (0 : ZMod M)=1 := by simpa only [Nat.cast_zero,pow_zero] using phase_nat e 0
  constructor
  · rw [← phase_nat,ZMod.natCast_self,hz]
  · intro i hi
    apply (ZMod.natCast_eq_zero_iff i M).mp
    apply phase_injective e
    rw [phase_nat,hz,hi]

/-- The direction y/x = x^r in a field of size (r+1)^2 has the full
projective cycle r+2. -/
theorem primitive_direction {M : ℕ} [NeZero M] (e : ZMod M ≃+ Additive Eˣ)
    (r : ℕ) (hr : 0 < r) (hM : M=r*(r+2)) :
    IsPrimitiveRoot ((phase e 1)^(r+1)/(phase e 1)) (r+2) := by
  have hx : phase e 1≠0 := (Additive.toMul (e 1)).ne_zero
  have he : (phase e 1)^(r+1)/(phase e 1)=(phase e 1)^r := by
    rw [pow_succ,mul_div_cancel_right₀ _ hx]
  rw [he]
  have hd : r∣M := ⟨r+2,hM⟩
  have h := (primitive_phase e).pow_of_dvd hr.ne' hd
  have hquot : M/r=r+2 := by rw [hM,Nat.mul_div_cancel_left _ hr]
  simpa only [hquot] using h

end

end W91.BosePrimitiveCycle
