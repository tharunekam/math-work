import SimpleRootProfile
import AlgebraicProfileReconstruction
import CoefficientProfile

namespace Erdos132.ClearedProfileRealization

open Polynomial
noncomputable section

/-- Evaluation with a continuous family of coefficient homomorphisms.
No specialization of a rational function field is assumed. -/
def value {R X : Type*} [CommRing R] (ρ : X → R →+* ℝ)
    (p : R[X]) (x : X × ℝ) : ℝ :=
  p.eval₂ (ρ x.1) x.2

theorem value_continuous {R X : Type*} [CommRing R] [TopologicalSpace X]
    (ρ : X → R →+* ℝ) (hρ : ∀ r, Continuous (fun x => ρ x r))
    (p : R[X]) : Continuous (value ρ p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : value ρ (p + q) = fun x => value ρ p x + value ρ q x := by
      funext x
      simp only [value, Polynomial.eval₂_add]
    rw [he]
    exact hp.add hq
  | monomial n r =>
    have he : value ρ (monomial n r) = fun x : X × ℝ => ρ x.1 r * x.2 ^ n := by
      funext x
      simp only [value, Polynomial.eval₂_monomial]
    rw [he]
    exact ((hρ r).comp continuous_fst).mul (continuous_snd.pow n)

/-- Evaluation after a rational coefficient map agrees with evaluation in
the real parameter family; works even for a noninjective map. -/
theorem value_specialized {R X T : Type*} [CommRing R]
    (ρ : X → R →+* ℝ) (ψ : T → R →+* ℚ) (φ : T → X)
    (compat : ∀ t r, ρ (φ t) r = algebraMap ℚ ℝ (ψ t r))
    (t : T) (z : ℝ) (p : R[X]) :
    value ρ p (φ t,z) = (p.map (ψ t)).eval₂ (algebraMap ℚ ℝ) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [value, Polynomial.map_add, Polynomial.eval₂_add] at *
    rw [hp,hq]
  | monomial n r =>
    simp only [value, Polynomial.map_monomial, Polynomial.eval₂_monomial, compat]

/-- A simple root yields the local nonvanishing factor required by the
guarded IVT. This removes that extra hypothesis from the presentation. -/
theorem simple_factor {R X : Type*} [CommRing R]
    (ρ : X → R →+* ℝ) (f : R[X]) (a : X) (b : ℝ)
    (hr : value ρ f (a,b) = 0) (hd : value ρ f.derivative (a,b) ≠ 0) :
    ∃ g : ℝ → ℝ, ContinuousAt g b ∧ g b ≠ 0 ∧
      ∀ z, value ρ f (a,z) = (z-b) * g z := by
  let p := f.map (ρ a)
  have hp : p.eval b = 0 := by simpa only [p, Polynomial.eval_map, value] using hr
  have hdp : p.derivative.eval b ≠ 0 := by
    simpa only [p, Polynomial.derivative_map, Polynomial.eval_map, value] using hd
  have hdiv : Polynomial.X - C b ∣ p := by
    simpa [hp] using (Polynomial.X_sub_C_dvd_sub_C_eval (p := p) (a := b))
  obtain ⟨q,hq⟩ := hdiv
  have hq0 : q.eval b ≠ 0 := by
    have h : p.derivative.eval b = q.eval b := by
      rw [hq, Polynomial.derivative_mul]
      simp
    exact fun hz => hdp (h.trans hz)
  refine ⟨fun z => q.eval z, q.continuous.continuousAt, hq0, ?_⟩
  intro z
  change f.eval₂ (ρ a) z = (z-b)*q.eval z
  rw [← Polynomial.eval_map, ← show p = f.map (ρ a) from rfl, hq]
  simp

/-- Simultaneous realization from an integral, coefficient-cleared
presentation. Equal numerator labels are divisible by f over R[X].
The original coordinates need not themselves be algebraic. The resulting
coordinates are the specialized numerators, not their quotients: common
positive squared scaling cannot change any ordered distance label.
Consequently no denominator guard at the NEW root is required. -/
theorem realize_cleared {R X T V : Type*} [CommRing R] [PseudoMetricSpace X]
    [Fintype V] (ρ : X → R →+* ℝ) (ψ : T → R →+* ℚ) (φ : T → X)
    (dense : DenseRange φ)
    (hρ : ∀ r, Continuous (fun x => ρ x r))
    (compat : ∀ t r, ρ (φ t) r = algebraMap ℚ ℝ (ψ t r))
    (P : V → Fin 2 → ℝ) (a : X) (b c : ℝ) (hc : 0 < c)
    (f : R[X]) (N : V × Fin 2 → R[X])
    (hr : value ρ f (a,b) = 0) (hd : value ρ f.derivative (a,b) ≠ 0)
    (scale : ∀ i j, value ρ (CoefficientProfile.dsq N (i,j)) (a,b) =
      c * AlgebraicProfileReconstruction.sq P i j)
    (relations : ∀ i j k l, AlgebraicProfileReconstruction.sq P i j =
      AlgebraicProfileReconstruction.sq P k l →
      f ∣ CoefficientProfile.dsq N (i,j) - CoefficientProfile.dsq N (k,l)) :
    ∃ Q : V → Fin 2 → ℝ,
      (∀ i k, IsAlgebraic ℚ (Q i k)) ∧
      (∀ i j k l,
        (AlgebraicProfileReconstruction.sq Q i j < AlgebraicProfileReconstruction.sq Q k l ↔
          AlgebraicProfileReconstruction.sq P i j < AlgebraicProfileReconstruction.sq P k l) ∧
        (AlgebraicProfileReconstruction.sq Q i j = AlgebraicProfileReconstruction.sq Q k l ↔
          AlgebraicProfileReconstruction.sq P i j = AlgebraicProfileReconstruction.sq P k l)) ∧
      (∀ i j, AlgebraicProfileReconstruction.sq Q i j = 0 ↔
        AlgebraicProfileReconstruction.sq P i j = 0) ∧
      (Function.Injective P → Function.Injective Q) := by
  classical
  let F := value ρ f
  let D : V × V → X × ℝ → ℝ := fun e => value ρ (CoefficientProfile.dsq N e)
  let G : Unit → X × ℝ → ℝ := fun _ x => (value ρ f.derivative x)^2
  obtain ⟨g,hg,hgn,hfactor⟩ := simple_factor ρ f a b hr hd
  have hidentity : ∀ i j, D i (a,b) = D j (a,b) →
      ∀ x, F x = 0 → (∀ k, 0 < G k x) → D i x = D j x := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he x hx _
    change value ρ (CoefficientProfile.dsq N (i,j)) (a,b) =
      value ρ (CoefficientProfile.dsq N (k,l)) (a,b) at he
    rw [scale,scale] at he
    obtain ⟨q,hq⟩ := relations i j k l (mul_left_cancel₀ (ne_of_gt hc) he)
    let ev := Polynomial.eval₂RingHom (ρ x.1) x.2
    have hh := congrArg ev hq
    change ev f = 0 at hx
    simp only [map_sub,map_mul,hx,zero_mul] at hh
    exact sub_eq_zero.mp hh
  have hpoly : ∀ t : T, ∀ z : ℝ, (∀ k, 0 < G k (φ t,z)) →
      ∃ p : Polynomial ℚ, p ≠ 0 ∧ ∀ w, F (φ t,w) =
        Polynomial.eval₂ (algebraMap ℚ ℝ) w p := by
    intro t z hguard
    refine ⟨f.map (ψ t),?_,fun w => value_specialized ρ ψ φ compat t w f⟩
    intro hz
    have hzero := value_specialized ρ ψ φ compat t z f.derivative
    rw [← Polynomial.derivative_map,hz] at hzero
    simp at hzero
    have h := hguard ()
    change 0 < (value ρ f.derivative (φ t,z))^2 at h
    rw [hzero] at h
    norm_num at h
  obtain ⟨t,z,p,hp,hroot,_,_,hlt,heq⟩ :=
    SimpleRootProfile.exact_profile_guarded φ dense F D G a b g
      (value_continuous ρ hρ f) (fun e => value_continuous ρ hρ _)
      (fun _ => (value_continuous ρ hρ _).pow 2)
      (fun _ => sq_pos_of_ne_zero hd) hg hgn hfactor hidentity hpoly
  let Q : V → Fin 2 → ℝ := fun i k => value ρ (N (i,k)) (φ t,z)
  have hza : IsAlgebraic ℚ z :=
    AlgebraicProfileReconstruction.algebraic_root z p hp hroot
  have hQ : ∀ i j, AlgebraicProfileReconstruction.sq Q i j = D (i,j) (φ t,z) := by
    intro i j
    simp only [AlgebraicProfileReconstruction.sq,Q,D,value,CoefficientProfile.dsq,
      Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow]
  have hprofile : ∀ i j k l,
      (AlgebraicProfileReconstruction.sq Q i j < AlgebraicProfileReconstruction.sq Q k l ↔
       AlgebraicProfileReconstruction.sq P i j < AlgebraicProfileReconstruction.sq P k l) ∧
      (AlgebraicProfileReconstruction.sq Q i j = AlgebraicProfileReconstruction.sq Q k l ↔
       AlgebraicProfileReconstruction.sq P i j = AlgebraicProfileReconstruction.sq P k l) := by
    intro i j k l
    rw [hQ,hQ,hlt,heq]
    change (value ρ (CoefficientProfile.dsq N (i,j)) (a,b) <
      value ρ (CoefficientProfile.dsq N (k,l)) (a,b) ↔ _) ∧
      (value ρ (CoefficientProfile.dsq N (i,j)) (a,b) =
      value ρ (CoefficientProfile.dsq N (k,l)) (a,b) ↔ _)
    rw [scale,scale]
    refine ⟨⟨?_, fun h => mul_lt_mul_of_pos_left h hc⟩,
      ⟨mul_left_cancel₀ (ne_of_gt hc), fun h => congrArg (c*·) h⟩⟩
    intro h
    exact lt_of_not_ge (fun h' => (not_lt_of_ge (mul_le_mul_of_nonneg_left h' hc.le)) h)
  have hzero : ∀ i j, AlgebraicProfileReconstruction.sq Q i j = 0 ↔
      AlgebraicProfileReconstruction.sq P i j = 0 := by
    intro i j
    simpa [AlgebraicProfileReconstruction.sq] using (hprofile i j i i).2
  refine ⟨Q,?_,hprofile,hzero,fun hi =>
    AlgebraicProfileReconstruction.injective_of_zero_profile P Q hi hzero⟩
  intro i k
  change IsAlgebraic ℚ (value ρ (N (i,k)) (φ t,z))
  rw [value_specialized ρ ψ φ compat]
  exact AlgebraicProfileReconstruction.algebraic_eval z hza ((N (i,k)).map (ψ t))

/-- Concrete coefficient ring for a finite transcendence parameter tuple.
All coefficient continuity and rational specialization conditions are
discharged here, rather than assumed for a rational function field. -/
def realCoeff {σ : Type*} (x : σ → ℝ) : MvPolynomial σ ℚ →+* ℝ :=
  MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x

theorem realCoeff_continuous {σ : Type*} (r : MvPolynomial σ ℚ) :
    Continuous (fun x : σ → ℝ => realCoeff x r) := by
  induction r using MvPolynomial.induction_on with
  | C a => simpa [realCoeff, MvPolynomial.eval₂Hom_C] using
      (continuous_const : Continuous (fun _ : σ → ℝ => (a : ℝ)))
  | add p q hp hq =>
    have he : (fun x : σ → ℝ => realCoeff x (p + q)) =
        fun x => realCoeff x p + realCoeff x q := by
      funext x
      exact map_add (realCoeff x) p q
    rw [he]
    exact hp.add hq
  | mul_X p i hp =>
    have he : (fun x : σ → ℝ => realCoeff x (p * MvPolynomial.X i)) =
        fun x => realCoeff x p * x i := by
      funext x
      simp only [map_mul, realCoeff, MvPolynomial.eval₂Hom_X']
    rw [he]
    exact hp.mul (continuous_apply i)

theorem realCoeff_rational {σ : Type*} (q : σ → ℚ) (r : MvPolynomial σ ℚ) :
    realCoeff (fun i => (q i : ℝ)) r =
      algebraMap ℚ ℝ (MvPolynomial.eval q r) := by
  change MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) (fun i => (q i : ℝ)) r =
      algebraMap ℚ ℝ (MvPolynomial.eval₂Hom (RingHom.id ℚ) q r)
  simp only [MvPolynomial.map_eval₂Hom, RingHom.comp_id]
  congr 1


/-- The actual parameter specialization endpoint for finitely many
multivariate rational-polynomial parameters, with a simple root and integral
divisibility witnesses. Only the existence of this presentation for an
arbitrary real placement remains upstream of this theorem. -/
theorem realize_multivariate {σ V : Type*} [Fintype σ] [Fintype V]
    (P : V → Fin 2 → ℝ) (a : σ → ℝ) (b c : ℝ) (hc : 0 < c)
    (f : Polynomial (MvPolynomial σ ℚ))
    (N : V × Fin 2 → Polynomial (MvPolynomial σ ℚ))
    (hr : value realCoeff f (a,b) = 0)
    (hd : value realCoeff f.derivative (a,b) ≠ 0)
    (scale : ∀ i j, value realCoeff (CoefficientProfile.dsq N (i,j)) (a,b) =
      c * AlgebraicProfileReconstruction.sq P i j)
    (relations : ∀ i j k l, AlgebraicProfileReconstruction.sq P i j =
      AlgebraicProfileReconstruction.sq P k l →
      f ∣ CoefficientProfile.dsq N (i,j) - CoefficientProfile.dsq N (k,l)) :
    ∃ Q : V → Fin 2 → ℝ,
      (∀ i k, IsAlgebraic ℚ (Q i k)) ∧
      (∀ i j k l,
        (AlgebraicProfileReconstruction.sq Q i j < AlgebraicProfileReconstruction.sq Q k l ↔
          AlgebraicProfileReconstruction.sq P i j < AlgebraicProfileReconstruction.sq P k l) ∧
        (AlgebraicProfileReconstruction.sq Q i j = AlgebraicProfileReconstruction.sq Q k l ↔
          AlgebraicProfileReconstruction.sq P i j = AlgebraicProfileReconstruction.sq P k l)) ∧
      (∀ i j, AlgebraicProfileReconstruction.sq Q i j = 0 ↔
        AlgebraicProfileReconstruction.sq P i j = 0) ∧
      (Function.Injective P → Function.Injective Q) := by
  exact realize_cleared realCoeff MvPolynomial.eval (fun q : σ → ℚ => fun i => (q i : ℝ))
    (SimpleRootProfile.rational_tuple_dense σ) realCoeff_continuous realCoeff_rational
    P a b c hc f N hr hd scale relations

end
end Erdos132.ClearedProfileRealization

#print axioms Erdos132.ClearedProfileRealization.value_continuous
#print axioms Erdos132.ClearedProfileRealization.value_specialized
#print axioms Erdos132.ClearedProfileRealization.simple_factor
#print axioms Erdos132.ClearedProfileRealization.realize_cleared
#print axioms Erdos132.ClearedProfileRealization.realCoeff_continuous
#print axioms Erdos132.ClearedProfileRealization.realCoeff_rational
#print axioms Erdos132.ClearedProfileRealization.realize_multivariate
