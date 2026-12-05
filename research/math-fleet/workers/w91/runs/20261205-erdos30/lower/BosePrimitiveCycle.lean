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

private theorem product_shift {A : Type*} [CommMonoid A] (f : ℕ → A)
    (n : ℕ) (h : f n=f 0) :
    (∏ j ∈ Finset.range n, f (j+1))=∏ j ∈ Finset.range n, f j := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [Finset.prod_range_succ (fun j => f (j+1)) k,Finset.prod_range_succ' f k,h]

private def factor (w : E) (j : ℕ) : Polynomial E := 1+C (w^j)*X

private theorem factor_comp (w : E) (j : ℕ) :
    (factor w j).comp (C w*X)=factor w (j+1) := by
  simp [factor,pow_succ,mul_assoc]

private theorem directions_comp (w : E) (n : ℕ) (hpow : w^n=1) :
    (directions w n).comp (C w*X)=directions w n := by
  have he : factor w n=factor w 0 := by
    unfold factor
    rw [hpow,pow_zero]
  calc
    (directions w n).comp (C w*X)=∏ j ∈ Finset.range n, (factor w j).comp (C w*X) :=
      Polynomial.prod_comp (Finset.range n) (factor w) (C w*X)
    _ = ∏ j ∈ Finset.range n, factor w (j+1) := Finset.prod_congr rfl (fun i _ => factor_comp w i)
    _ = directions w n := product_shift (factor w) n he

private theorem middle_coeff_eq_zero (P : Polynomial E) (w : E) (n i : ℕ)
    (hw : IsPrimitiveRoot w n) (hinv : P.comp (C w*X)=P)
    (hi : 0 < i) (hin : i < n) : P.coeff i=0 := by
  have hpow : w^i≠1 := by
    intro h
    exact (Nat.not_le_of_gt hin) (Nat.le_of_dvd hi (hw.dvd_of_pow_eq_one i h))
  have h := congrArg (fun Q : Polynomial E => Q.coeff i) hinv
  change (P.comp (C w*X)).coeff i=P.coeff i at h
  rw [comp_C_mul_X_coeff] at h
  apply (mul_eq_zero.mp (show P.coeff i*(w^i-1)=0 by linear_combination h)).resolve_right
  exact sub_ne_zero.mpr hpow

private theorem binomial_of_comp_invariant (P : Polynomial E) (w : E) (n : ℕ) (hn : 0 < n)
    (hw : IsPrimitiveRoot w n) (hinv : P.comp (C w*X)=P)
    (hdeg : P.natDegree≤n) (hc0 : P.coeff 0=1) :
    P=1-C (-(P.coeff n))*X^n := by
  have h1 (k : ℕ) (hk : 0 < k) : (1 : Polynomial E).coeff k=0 :=
    coeff_eq_zero_of_natDegree_lt (by simpa using hk)
  ext i
  by_cases h0 : i=0
  · subst i
    simp [hc0,Ne.symm hn.ne']
  by_cases he : i=n
  · subst i
    simp [h1 n hn]
  have hc : P.coeff i=0 := by
    by_cases hi : n < i
    · exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hi)
    · exact middle_coeff_eq_zero P w n i hw hinv (by omega) (by omega)
  simp [hc,he,h1 i (Nat.pos_of_ne_zero h0)]

/-- The cyclic shift of directions is scaling the indeterminate by w.
Primitivity forces every nonconstant coefficient below n to vanish. -/
theorem primitive_cycle_binomial (w : E) (n : ℕ) (hn : 0 < n) (hw : IsPrimitiveRoot w n) :
    ∃ c : E, (∏ j ∈ Finset.range n, (1+C (w^j)*X : Polynomial E)) = 1-C c*X^n := by
  refine ⟨-(directions w n).coeff n,?_⟩
  apply binomial_of_comp_invariant (directions w n) w n hn hw (directions_comp w n hw.pow_eq_one)
    (directions_degree w n)
  rw [coeff_zero_eq_eval_zero]
  simp [directions,eval_prod]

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
