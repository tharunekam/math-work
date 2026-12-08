import Mathlib

/-! # Fourier frequencies of genuine finite cubes

For every finite abelian group, a real function bounded by one, and an arbitrary number
of fixed directions, large normalized cube mass yields a large Fourier coefficient on
a quantitatively dense set of actual direction tuples. All expectations are normalized.
The finite character computations follow MattGaiser’s formal development of the Erdős
142 local quadratic inverse. The Boolean head/tail calculation adapts M2gabyte’s
decomposition in open-math-agents PR 35860. -/

namespace OMA.FiniteFourierCubes

open Finset
open scoped BigOperators ComplexConjugate

section Characters

variable {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]

noncomputable def fourierCoeff (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  𝔼 x : G, conj (χ x) * f x

lemma fourierCoeff_eq_inner (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff f χ = ⟪(χ : G → ℂ), f⟫ₙ_[ℂ] := by
  simp only [fourierCoeff, RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply, mul_comm]

lemma fourierCoeff_char (χ ψ : AddChar G ℂ) :
    fourierCoeff (fun x => ψ x) χ = if χ = ψ then 1 else 0 := by
  rw [fourierCoeff_eq_inner]
  exact AddChar.wInner_cWeight_eq_boole χ ψ

lemma fourierCoeff_mul (c : ℂ) (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => c * f x) χ = c * fourierCoeff f χ := by
  unfold fourierCoeff
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro x _
  ring

lemma fourierCoeff_sum (f : I → G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => ∑ i : I, f i x) χ = ∑ i : I, fourierCoeff (f i) χ := by
  simp only [fourierCoeff, Finset.mul_sum, Finset.expect_sum_comm]

lemma fourierCoeff_eq_repr (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff f χ = (AddChar.complexBasis G).repr f χ := by
  classical
  let b := AddChar.complexBasis G
  have hsum : (fun x => ∑ ψ : AddChar G ℂ, b.repr f ψ * ψ x) = f := by
    funext x
    simpa only [b, Fintype.sum_apply, Pi.smul_apply, smul_eq_mul,
      AddChar.complexBasis_apply] using congrFun (b.sum_repr f) x
  calc
    fourierCoeff f χ =
        fourierCoeff (fun x => ∑ ψ : AddChar G ℂ, b.repr f ψ * ψ x) χ :=
      congrArg (fun g => fourierCoeff g χ) hsum.symm
    _ = ∑ ψ : AddChar G ℂ, b.repr f ψ * (if χ = ψ then 1 else 0) := by
      rw [fourierCoeff_sum]
      simp only [fourierCoeff_mul, fourierCoeff_char]
    _ = b.repr f χ := by simp

omit [AddCommGroup G] in
lemma compactInner_sum_right (f : G → ℂ) (g : I → G → ℂ) :
    ⟪f, (∑ i : I, g i)⟫ₙ_[ℂ] = ∑ i : I, ⟪f, g i⟫ₙ_[ℂ] := by
  simp only [RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply,
    Fintype.sum_apply, Finset.sum_mul, Finset.expect_sum_comm]

lemma fourier_parseval_complex (f : G → ℂ) :
    ⟪f, f⟫ₙ_[ℂ] =
      ∑ χ : AddChar G ℂ, conj (fourierCoeff f χ) * fourierCoeff f χ := by
  classical
  have hs := congrArg (fun g : G → ℂ => ⟪f, g⟫ₙ_[ℂ])
    ((AddChar.complexBasis G).sum_repr f)
  rw [compactInner_sum_right] at hs
  simp only [RCLike.wInner_smul_right, smul_eq_mul,
    AddChar.complexBasis_apply, ← fourierCoeff_eq_repr] at hs
  calc
    ⟪f, f⟫ₙ_[ℂ] = ∑ χ : AddChar G ℂ, fourierCoeff f χ * ⟪f, χ⟫ₙ_[ℂ] := hs.symm
    _ = ∑ χ : AddChar G ℂ, conj (fourierCoeff f χ) * fourierCoeff f χ := by
      apply Finset.sum_congr rfl
      intro χ _
      have hc : ⟪f, (χ : G → ℂ)⟫ₙ_[ℂ] = conj (fourierCoeff f χ) := by
        rw [fourierCoeff_eq_inner, RCLike.conj_wInner_symm]
      rw [hc]
      ring

lemma fourier_parseval (f : G → ℂ) :
    (∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff f χ)) =
      𝔼 x : G, Complex.normSq (f x) := by
  have h := congrArg Complex.re (fourier_parseval_complex f)
  simpa only [RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply,
    Complex.mul_conj, ← Complex.normSq_eq_conj_mul_self,
    Complex.re_expect, Complex.re_sum, Complex.ofReal_re] using h.symm

lemma fourier_mass_le_one (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff f χ)) ≤ 1 := by
  rw [fourier_parseval]
  have hb (x : G) : Complex.normSq (f x) ≤ 1 := by
    simpa only [Complex.normSq_eq_norm_sq, one_pow] using
      pow_le_pow_left₀ (norm_nonneg (f x)) (hf x) 2
  simpa only [Fintype.expect_const] using
    Finset.expect_le_expect (s := Finset.univ) (fun x _ => hb x)

omit [AddCommGroup G] in
lemma complex_conj_expect (f : G → ℂ) :
    conj (𝔼 x : G, f x) = 𝔼 x : G, conj (f x) := by
  exact map_expect (starRingEnd ℂ) f Finset.univ

lemma character_mul_conj (χ : AddChar G ℂ) (x : G) :
    χ x * conj (χ x) = 1 := by
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, χ.norm_apply,
    one_pow, Complex.ofReal_one]

lemma fourierCoeff_shift (f : G → ℂ) (a : G) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => f (x + a)) χ = χ a * fourierCoeff f χ := by
  have hp (x : G) : conj (χ x) * f (x + a) =
      χ a * (conj (χ (x + a)) * f (x + a)) := by
    symm
    calc
      χ a * (conj (χ (x + a)) * f (x + a)) =
          (χ a * conj (χ a)) * (conj (χ x) * f (x + a)) := by
        rw [AddChar.map_add_eq_mul, map_mul]
        ring
      _ = conj (χ x) * f (x + a) := by rw [character_mul_conj, one_mul]
  calc
    fourierCoeff (fun x => f (x + a)) χ =
        𝔼 x : G, χ a * (conj (χ (x + a)) * f (x + a)) :=
      Finset.expect_congr rfl (fun x _ => hp x)
    _ = χ a * (𝔼 x : G, conj (χ (x + a)) * f (x + a)) :=
      (Finset.mul_expect _ _ _).symm
    _ = χ a * fourierCoeff f χ := by
      apply congrArg (fun z : ℂ => χ a * z)
      exact Fintype.expect_equiv (Equiv.addRight a) _ _ (fun x => rfl)

noncomputable def complexCorrelation (f : G → ℂ) (h : G) : ℂ :=
  𝔼 x : G, conj (f x) * f (x + h)

lemma fourierCoeff_correlation (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (complexCorrelation f) χ =
      conj (fourierCoeff f χ) * fourierCoeff f χ := by
  calc
    fourierCoeff (complexCorrelation f) χ =
        𝔼 h : G, 𝔼 x : G, conj (χ h) * conj (f x) * f (x + h) := by
      simp only [fourierCoeff, complexCorrelation, Finset.mul_expect, mul_assoc]
    _ = 𝔼 x : G, 𝔼 h : G, conj (f x) * (conj (χ h) * f (h + x)) := by
      rw [Finset.expect_comm]
      apply Finset.expect_congr rfl
      intro x _
      apply Finset.expect_congr rfl
      intro h _
      rw [add_comm h x]
      ring
    _ = 𝔼 x : G, conj (f x) * fourierCoeff (fun h => f (h + x)) χ := by
      simp only [fourierCoeff, Finset.mul_expect]
    _ = 𝔼 x : G, conj (f x) * (χ x * fourierCoeff f χ) := by
      simp_rw [fourierCoeff_shift]
    _ = (𝔼 x : G, conj (f x) * χ x) * fourierCoeff f χ := by
      rw [Finset.expect_mul]
      apply Finset.expect_congr rfl
      intro x _
      ring
    _ = conj (fourierCoeff f χ) * fourierCoeff f χ := by
      apply congrArg (fun z : ℂ => z * fourierCoeff f χ)
      rw [fourierCoeff, complex_conj_expect]
      apply Finset.expect_congr rfl
      intro x _
      simp [mul_comm]

lemma fourierCoeff_correlation_normSq (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (complexCorrelation f) χ = (Complex.normSq (fourierCoeff f χ) : ℂ) := by
  rw [fourierCoeff_correlation, Complex.normSq_eq_conj_mul_self]

lemma correlation_fourth_moment (f : G → ℂ) :
    (𝔼 h : G, Complex.normSq (complexCorrelation f h)) =
      ∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff f χ) ^ 2 := by
  rw [← fourier_parseval]
  apply Finset.sum_congr rfl
  intro χ _
  rw [fourierCoeff_correlation_normSq, Complex.normSq_ofReal, pow_two]

theorem exists_large_fourierCoeff (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (α : ℝ)
    (hE : α ≤ 𝔼 h : G, Complex.normSq (complexCorrelation f h)) :
    ∃ χ : AddChar G ℂ, α ≤ Complex.normSq (fourierCoeff f χ) := by
  classical
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun ψ : AddChar G ℂ => Complex.normSq (fourierCoeff f ψ)) Finset.univ_nonempty
  have hmass := fourier_mass_le_one f hf
  have hb : (∑ ψ : AddChar G ℂ, Complex.normSq (fourierCoeff f ψ) ^ 2) ≤
      Complex.normSq (fourierCoeff f χ) := by
    calc
      _ ≤ ∑ ψ : AddChar G ℂ,
          Complex.normSq (fourierCoeff f χ) * Complex.normSq (fourierCoeff f ψ) := by
        apply Finset.sum_le_sum
        intro ψ hψ
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hmax ψ hψ) (Complex.normSq_nonneg _)
      _ = Complex.normSq (fourierCoeff f χ) *
          (∑ ψ : AddChar G ℂ, Complex.normSq (fourierCoeff f ψ)) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ Complex.normSq (fourierCoeff f χ) * 1 :=
        mul_le_mul_of_nonneg_left hmass (Complex.normSq_nonneg _)
      _ = _ := mul_one _
  rw [correlation_fourth_moment] at hE
  exact ⟨χ, hE.trans hb⟩

lemma complexCorrelation_ofReal (f : G → ℝ) (h : G) :
    complexCorrelation (fun x => (f x : ℂ)) h =
      ((𝔼 x : G, f x * f (x + h)) : ℝ) := by
  unfold complexCorrelation
  rw [Complex.ofReal_expect]
  apply Finset.expect_congr rfl
  intro x _
  simp only [Complex.conj_ofReal, Complex.ofReal_mul]

end Characters

section Quadratic

variable {K : Type*} [AddCommGroup K] [Fintype K]
variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma expect_pair (f : X → Y → ℝ) :
    (𝔼 p : X × Y, f p.1 p.2) = 𝔼 x : X, 𝔼 y : Y, f x y := by
  simpa only [Finset.univ_product_univ] using
    Finset.expect_product (Finset.univ : Finset X) (Finset.univ : Finset Y)
      (fun p : X × Y => f p.1 p.2)

lemma mean_square (f : X → ℝ) :
    (𝔼 x : X, f x) ^ 2 = 𝔼 p : X × X, f p.1 * f p.2 := by
  calc
    (𝔼 x : X, f x) ^ 2 = 𝔼 x : X, 𝔼 y : X, f x * f y := by
      rw [pow_two, Fintype.expect_mul_expect]
    _ = 𝔼 p : X × X, f p.1 * f p.2 := (expect_pair (fun x y => f x * f y)).symm

lemma mul_bounded {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  simpa using mul_le_mul ha hb (abs_nonneg b) (by norm_num : (0 : ℝ) ≤ 1)

noncomputable def quadraticEnergy (f : K → ℝ) : ℝ :=
  𝔼 p : K × K × K,
    f p.1 * f (p.1 + p.2.1) * f (p.1 + p.2.2) * f (p.1 + p.2.1 + p.2.2)

lemma quadraticEnergy_eq_mean_square (f : K → ℝ) :
    quadraticEnergy f = 𝔼 h : K, (𝔼 x : K, f x * f (x + h)) ^ 2 := by
  let e : K × K × K ≃ K × (K × K) :=
    { toFun := fun p => (p.2.1, (p.1, p.1 + p.2.2))
      invFun := fun p => (p.2.1, p.1, p.2.2 - p.2.1)
      left_inv := by
        rintro ⟨x, a, b⟩
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · dsimp
            abel
      right_inv := by
        rintro ⟨a, ⟨x, y⟩⟩
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · dsimp
            abel }
  unfold quadraticEnergy
  simp_rw [mean_square]
  rw [← expect_pair]
  refine Fintype.expect_equiv e _ _ ?_
  rintro ⟨x, a, b⟩
  dsimp [e]
  rw [show x + b + a = x + a + b by abel]
  ring

lemma quadraticEnergy_le_one (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    quadraticEnergy f ≤ 1 := by
  unfold quadraticEnergy
  have hp (p : K × K × K) :
      f p.1 * f (p.1 + p.2.1) * f (p.1 + p.2.2) * f (p.1 + p.2.1 + p.2.2) ≤ 1 :=
    (le_abs_self _).trans
      (mul_bounded (mul_bounded (mul_bounded (hf _) (hf _)) (hf _)) (hf _))
  simpa only [Fintype.expect_const] using
    Finset.expect_le_expect (s := Finset.univ) (fun p _ => hp p)

lemma quadraticEnergy_eq_fourier (f : K → ℝ) :
    quadraticEnergy f =
      ∑ χ : AddChar K ℂ, Complex.normSq (fourierCoeff (fun x => (f x : ℂ)) χ) ^ 2 := by
  calc
    quadraticEnergy f = 𝔼 h : K, (𝔼 x : K, f x * f (x + h)) ^ 2 :=
      quadraticEnergy_eq_mean_square f
    _ = 𝔼 h : K, Complex.normSq (complexCorrelation (fun x => (f x : ℂ)) h) := by
      apply Finset.expect_congr rfl
      intro h _
      rw [complexCorrelation_ofReal, Complex.normSq_ofReal, pow_two]
    _ = _ := correlation_fourth_moment _

theorem quadratic_inverse (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1) (α : ℝ)
    (hE : α ≤ quadraticEnergy f) :
    ∃ χ : AddChar K ℂ, α ≤ Complex.normSq (fourierCoeff (fun x => (f x : ℂ)) χ) := by
  have hc : ∀ x : K, ‖(f x : ℂ)‖ ≤ 1 := by
    intro x
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hf x
  apply exists_large_fourierCoeff _ hc α
  rw [correlation_fourth_moment, ← quadraticEnergy_eq_fourier]
  exact hE

end Quadratic

private lemma expect_head_tail {G : Type*} [Fintype G] {n : ℕ}
    (F : (Fin (n + 1) → G) → ℝ) :
    (𝔼 h, F h) = 𝔼 v : G, 𝔼 t : Fin n → G, F (Fin.cons v t) := by
  classical
  calc
    _ = 𝔼 p : G × (Fin n → G), F (Fin.cons p.1 p.2) :=
      (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (n+1) => G) _ _ (fun _ => rfl)).symm
    _ = _ := by
      simpa only [univ_product_univ] using
        (expect_product' (univ : Finset G) (univ : Finset (Fin n → G))
          (fun v t => F (Fin.cons v t)))

private lemma cube_head_tail {G : Type*} [AddCommMonoid G] {n : ℕ}
    (f : G → ℝ) (x v : G) (t : Fin n → G) :
    (∏ w : Fin (n+1) → Bool, f (x + ∑ j, if w j then Fin.cons v t j else 0)) =
      (∏ w : Fin n → Bool, f (x + v + ∑ j, if w j then t j else 0)) *
      (∏ w : Fin n → Bool, f (x + ∑ j, if w j then t j else 0)) := by
  classical
  let F (w : Fin (n+1) → Bool) := f (x + ∑ j, if w j then Fin.cons v t j else 0)
  change (∏ w, F w) = _
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).prod_comp F]
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  change (∏ w, F (Fin.cons true w)) * (∏ w, F (Fin.cons false w)) = _
  simp only [F, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, if_true, if_false,
    Bool.false_eq_true, zero_add, add_assoc]

/-- The product of all cube translates along a tuple of directions. -/

noncomputable def multiDerivative {G : Type*} [AddCommMonoid G] {n : ℕ}
    (f : G → ℝ) (t : Fin n → G) (x : G) : ℝ :=
  ∏ w : Fin n → Bool, f (x+∑ j, if w j then t j else 0)

theorem derivative_bound {G : Type*} [AddCommMonoid G] {n : ℕ} (f : G → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (t : Fin n → G) (x : G) : |multiDerivative f t x| ≤ 1 := by
  unfold multiDerivative
  rw [abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hf _)

/-- Fixing n genuine directions leaves a four-vertex cube, including n=0. -/
theorem cube_as_mean_quadratic {K : Type*} [AddCommGroup K] [Fintype K]
    (n : ℕ) (f : K → ℝ) :
    (𝔼 x : K, 𝔼 h : Fin (n+2) → K,
      ∏ w : Fin (n+2) → Bool, f (x+∑ j, if w j then h j else 0)) =
    𝔼 t : Fin n → K, quadraticEnergy (multiDerivative f t) := by
  classical
  let B (t : Fin n → K) (x a b : K) :=
    let D := multiDerivative f t
    D x * D (x+a) * D (x+b) * D (x+a+b)
  have expand (x a b : K) (t : Fin n → K) :
      (∏ w : Fin (n+2) → Bool, f (x+∑ j,
        if w j then Fin.cons a (Fin.cons b t) j else 0)) = B t x a b := by
    rw [cube_head_tail,cube_head_tail,cube_head_tail]
    dsimp [B,multiDerivative]
    ring
  have pack (t : Fin n → K) :
      (𝔼 x : K, 𝔼 a : K, 𝔼 b : K, B t x a b) =
      quadraticEnergy (multiDerivative f t) := by
    calc
      _ = 𝔼 x : K, 𝔼 e : K × K, B t x e.1 e.2 := by
        congr 1
        funext x
        exact (expect_pair (B t x)).symm
      _ = _ := (expect_pair (fun x (e : K × K) => B t x e.1 e.2)).symm
  calc
    _ = 𝔼 x : K, 𝔼 a : K, 𝔼 b : K, 𝔼 t : Fin n → K, B t x a b := by
      congr 1
      funext x
      rw [expect_head_tail]
      congr 1
      funext a
      rw [expect_head_tail]
      exact expect_congr rfl (fun b _ => expect_congr rfl (fun t _ => expand x a b t))
    _ = 𝔼 x : K, 𝔼 a : K, 𝔼 t : Fin n → K, 𝔼 b : K, B t x a b := by
      congr 1
      funext x
      congr 1
      funext a
      exact expect_comm _ _ _
    _ = 𝔼 x : K, 𝔼 t : Fin n → K, 𝔼 a : K, 𝔼 b : K, B t x a b := by
      congr 1
      funext x
      exact expect_comm _ _ _
    _ = 𝔼 t : Fin n → K, 𝔼 x : K, 𝔼 a : K, 𝔼 b : K, B t x a b := expect_comm _ _ _
    _ = _ := expect_congr rfl (fun t _ => pack t)

/-- The normalized mass equals the fourth Fourier moment of the actual
lower derivatives, on any finite abelian group. -/
theorem cube_fourier_fourth_moment {K : Type*} [AddCommGroup K] [Fintype K]
    (n : ℕ) (f : K → ℝ) :
    (𝔼 x : K, 𝔼 h : Fin (n+2) → K,
      ∏ w : Fin (n+2) → Bool, f (x+∑ j, if w j then h j else 0)) =
    𝔼 t : Fin n → K, ∑ χ : AddChar K ℂ, Complex.normSq
      (fourierCoeff (fun x => (multiDerivative f t x : ℂ)) χ) ^ 2 := by
  rw [cube_as_mean_quadratic]
  exact expect_congr rfl (fun t _ => quadraticEnergy_eq_fourier (multiDerivative f t))

/-- Choose one true squared Fourier amplitude at each good tuple.
The same threshold lower-bounds the fraction of all direction tuples. -/
theorem cube_direct_frequency_seed {K : Type*} [AddCommGroup K] [Fintype K]
    (n : ℕ) (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1) {α : ℝ} (ha : 0 ≤ α)
    (hE : α ≤ 𝔼 x : K, 𝔼 h : Fin (n+2) → K,
      ∏ w : Fin (n+2) → Bool, f (x+∑ j, if w j then h j else 0)) :
    ∃ (ξ : (Fin n → K) → AddChar K ℂ) (A : Finset (Fin n → K)),
      α/2 * (Fintype.card (Fin n → K) : ℝ) ≤ A.card ∧
      ∀ t ∈ A, α/2 ≤ Complex.normSq
        (fourierCoeff (fun x => (multiDerivative f t x : ℂ)) (ξ t)) := by
  classical
  let q (t : Fin n → K) := quadraticEnergy (multiDerivative f t)
  let A : Finset (Fin n → K) := univ.filter (fun t => α/2 ≤ q t)
  have hm (t : Fin n → K) : t ∈ A ↔ α/2 ≤ q t := by simp [A]
  have bound (t : Fin n → K) :
      q t ≤ α/2 + (if t ∈ A then (1:ℝ) else 0) := by
    by_cases hit : t ∈ A
    · rw [if_pos hit]
      have h := quadraticEnergy_le_one (multiDerivative f t) (derivative_bound f hf t)
      dsimp [q]
      linarith
    · rw [if_neg hit, add_zero]
      exact (lt_of_not_ge (fun h => hit ((hm t).2 h))).le
  have av := Finset.expect_le_expect (s := Finset.univ) (fun t _ => bound t)
  rw [Finset.expect_add_distrib, Fintype.expect_const] at av
  rw [cube_as_mean_quadratic] at hE
  have total : α/2 ≤ 𝔼 t, (if t ∈ A then (1:ℝ) else 0) := by
    change α ≤ 𝔼 t, q t at hE
    linarith
  rw [Fintype.expect_eq_sum_div_card] at total
  have mass : α/2 ≤ (A.card : ℝ) / (Fintype.card (Fin n → K) : ℝ) := by
    simpa [Finset.sum_boole] using total
  have pick (t : Fin n → K) : ∃ χ : AddChar K ℂ, t ∈ A →
      α/2 ≤ Complex.normSq (fourierCoeff (fun x => (multiDerivative f t x : ℂ)) χ) := by
    by_cases hit : t ∈ A
    · obtain ⟨χ, hχ⟩ := quadratic_inverse (multiDerivative f t)
        (derivative_bound f hf t) (α/2) ((hm t).1 hit)
      exact ⟨χ, fun _ => hχ⟩
    · exact ⟨0, fun h => (hit h).elim⟩
  choose ξ hξ using pick
  exact ⟨ξ, A, (le_div_iff₀ (by exact_mod_cast Fintype.card_pos :
    (0 : ℝ) < Fintype.card (Fin n → K))).mp mass, hξ⟩

end OMA.FiniteFourierCubes
