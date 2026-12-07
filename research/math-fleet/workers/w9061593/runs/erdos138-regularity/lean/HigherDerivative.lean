import CubicStructured

/-! A consequence of nonuniformity in arbitrary dimension: a positive
proportion of lower derivatives satisfy a genuine quantitative cubic inverse.
The Boolean cube calculation adapts @M2gabyte's decomposition in PR #35860.
The local quadratic inverse is @MattGaiser's Erdős 142 formalization. -/

namespace E138Regularity.Higher

open Finset OMA.AP4Counting
open scoped BigOperators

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

/-- At dimension n+3 the normalized Gowers cube is exactly the mean of
the cubic energies of all n-fold multiplicative derivatives. -/
theorem cube_as_cubic {K : Type*} [Field K] [Fintype K] (n : ℕ) (f : K → ℝ) :
    (𝔼 x : K, 𝔼 h : Fin (n+3) → K,
      ∏ w : Fin (n+3) → Bool, f (x+∑ j, if w j then h j else 0)) =
    𝔼 t : Fin n → K, cubicEnergy (multiDerivative f t) := by
  classical
  let B (t : Fin n → K) (x a b c : K) :=
    let D := multiDerivative f t
    D x*D (x+a)*D (x+b)*D (x+a+b)*D (x+c)*D (x+a+c)*D (x+b+c)*D (x+a+b+c)
  have expand (x a b c : K) (t : Fin n → K) :
      (∏ w : Fin (n+3) → Bool, f (x+∑ j, if w j then Fin.cons a (Fin.cons b (Fin.cons c t)) j else 0)) =
        B t x a b c := by
    rw [cube_head_tail,cube_head_tail,cube_head_tail,cube_head_tail,cube_head_tail,cube_head_tail,cube_head_tail]
    dsimp [B,multiDerivative]
    ring
  have pack (t : Fin n → K) : (𝔼 x : K, 𝔼 a : K, 𝔼 b : K, 𝔼 c : K, B t x a b c) =
      cubicEnergy (multiDerivative f t) := by
    rw [cubicEnergy_eq_standardCubic]
    calc
      _ = 𝔼 x : K, 𝔼 a : K, 𝔼 z : K×K, B t x a z.1 z.2 := by
        congr 1; funext x; congr 1; funext a
        exact (expect_pair (B t x a)).symm
      _ = 𝔼 x : K, 𝔼 z : K×K×K, B t x z.1 z.2.1 z.2.2 := by
        congr 1; funext x
        exact (expect_pair (fun (a:K) (z:K×K) => B t x a z.1 z.2)).symm
      _ = _ := (expect_pair (fun (x:K) (z:K×K×K) => B t x z.1 z.2.1 z.2.2)).symm
  calc
    _ = 𝔼 x : K, 𝔼 a : K, 𝔼 b : K, 𝔼 c : K, 𝔼 t : Fin n → K, B t x a b c := by
      congr 1; funext x
      rw [expect_head_tail]
      congr 1; funext a
      rw [expect_head_tail]
      congr 1; funext b
      rw [expect_head_tail]
      congr 1; funext c
      exact expect_congr rfl (fun t _ => expand x a b c t)
    _ = 𝔼 x : K, 𝔼 a : K, 𝔼 b : K, 𝔼 t : Fin n → K, 𝔼 c : K, B t x a b c := by
      congr 1; funext x; congr 1; funext a; congr 1; funext b; exact expect_comm _ _ _
    _ = 𝔼 x : K, 𝔼 a : K, 𝔼 t : Fin n → K, 𝔼 b : K, 𝔼 c : K, B t x a b c := by
      congr 1; funext x; congr 1; funext a; exact expect_comm _ _ _
    _ = 𝔼 x : K, 𝔼 t : Fin n → K, 𝔼 a : K, 𝔼 b : K, 𝔼 c : K, B t x a b c := by
      congr 1; funext x; exact expect_comm _ _ _
    _ = 𝔼 t : Fin n → K, 𝔼 x : K, 𝔼 a : K, 𝔼 b : K, 𝔼 c : K, B t x a b c := expect_comm _ _ _
    _ = _ := expect_congr rfl (fun t _ => pack t)

/-- An explicit positive proportion of derivative directions carry a
locally coherent quadratic modulation on a long nonconstant progression. -/
theorem many_quadratic_orbits {p n : ℕ} [Fact p.Prime] (f : ZMod p → ℝ)
    (hf : ∀ x, |f x| ≤ 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (size : (2:ℝ)^220*Real.log (3/δ)^12 ≤ Real.log (p:ℝ))
    (failure : 2*δ^8 ≤ 𝔼 x : ZMod p, 𝔼 h : Fin (n+3) → ZMod p,
      ∏ w : Fin (n+3) → Bool, f (x+∑ j, if w j then h j else 0)) :
    ∃ S : Finset (Fin n → ZMod p),
      δ^8*(Fintype.card (Fin n → ZMod p):ℝ) ≤ (S.card:ℝ) ∧
      ∀ t ∈ S, ∃ (L : ℕ) (q : ZMod p) (A B : ZMod p → ℝ),
        q ≠ 0 ∧ Real.exp (Real.log (p:ℝ)/((2:ℝ)^220*Real.log (3/δ)^12)) ≤ (L:ℝ) ∧
        L ≤ p ∧ (p:ℝ)*(L:ℝ)*Real.exp (-((2:ℝ)^220*Real.log (3/δ)^12)) ≤
          ∑ a : ZMod p, ‖∑ j ∈ range L, (multiDerivative f t (a+j • q):ℂ)*quadraticPhase (A a) (B a) j‖ := by
  classical
  let S := univ.filter (fun t : Fin n → ZMod p => δ^8 ≤ cubicEnergy (multiDerivative f t))
  have caps (t : Fin n → ZMod p) : cubicEnergy (multiDerivative f t) ≤ 1 := by
    rw [cubicEnergy_eq_derivative]
    simpa only [Fintype.expect_const] using Finset.expect_le_expect (s:=univ)
      (fun h _ => quadraticEnergy_le_one _ (derivative_bounded _ (derivative_bound f hf t) h))
  have bar (t : Fin n → ZMod p) :
      cubicEnergy (multiDerivative f t) ≤ δ^8+(if t ∈ S then 1 else 0) := by
    by_cases h : t ∈ S
    · rw [if_pos h]; linarith [caps t,pow_nonneg hδ.le 8]
    · have lt : cubicEnergy (multiDerivative f t) < δ^8 := by simpa [S,not_le] using h
      rw [if_neg h,add_zero]; exact lt.le
  have avg := Finset.expect_le_expect (s:=univ) (fun t _ => bar t)
  rw [expect_add_distrib,Fintype.expect_const] at avg
  have id : (𝔼 t : Fin n → ZMod p, if t ∈ S then (1:ℝ) else 0) =
      (S.card:ℝ)/(Fintype.card (Fin n → ZMod p):ℝ) := by
    rw [Fintype.expect_eq_sum_div_card,sum_boole]
    simp
  rw [id] at avg
  rw [cube_as_cubic] at failure
  refine ⟨S,(le_div_iff₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin n → ZMod p)))).mp (by linarith),?_⟩
  intro t ht
  exact quasipolynomial_local_inverse (multiDerivative f t) (derivative_bound f hf t) δ hδ hδ1 size (mem_filter.mp ht).2

end E138Regularity.Higher
