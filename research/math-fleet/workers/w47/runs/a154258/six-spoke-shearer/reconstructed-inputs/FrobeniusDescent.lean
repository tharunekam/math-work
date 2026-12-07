import Mathlib

namespace A154258.FrobeniusDescent

open Polynomial

/-- The candidate conjugates are specified by their exponents. -/
noncomputable def orbitPolynomial {R : Type*} [CommRing R] (b : R) (s : Finset ℕ) :
    Polynomial R := ∏ e ∈ s, (X - C (b ^ e))

theorem map_orbitPolynomial {R K : Type*} [CommRing R] [CommRing K]
    (red : R →+* K) (b : R) (s : Finset ℕ) :
    (orbitPolynomial b s).map red = orbitPolynomial (red b) s := by
  classical
  simp [orbitPolynomial, Polynomial.map_prod]

theorem eval_orbitPolynomial_eq_zero {K : Type*} [Field K]
    (b x : K) (s : Finset ℕ) :
    (orbitPolynomial b s).eval x = 0 ↔ ∃ e ∈ s, x = b ^ e := by
  classical
  simp only [orbitPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff, sub_eq_zero]

/-- In a field the split product identifies one exponent that works modulo
the entire order of the unit. -/
theorem common_exponent_of_stable_product {K : Type*} [Field K]
    (φ : K →+* K) (b : Kˣ) (s : Finset ℕ) (p : ℕ) (one_mem : 1 ∈ s)
    (on_b : φ (b : K) = (b : K) ^ p)
    (stable : (orbitPolynomial (b : K) s).map φ = orbitPolynomial (b : K) s) :
    ∃ e ∈ s, p ≡ e [MOD orderOf b] := by
  have root : (orbitPolynomial (b : K) s).eval (b : K) = 0 :=
    (eval_orbitPolynomial_eq_zero _ _ _).2 ⟨1, one_mem, (pow_one _).symm⟩
  have image : (orbitPolynomial (b : K) s).eval (φ (b : K)) = 0 := by
    calc
      _ = ((orbitPolynomial (b : K) s).map φ).eval (φ (b : K)) := by rw [stable]
      _ = φ ((orbitPolynomial (b : K) s).eval (b : K)) := by simp
      _ = 0 := by rw [root, map_zero]
  obtain ⟨e, he, eq⟩ := (eval_orbitPolynomial_eq_zero _ _ _).1 image
  rw [on_b] at eq
  have units_eq : b ^ p = b ^ e := by
    apply Units.ext
    simpa using eq
  exact ⟨e, he, pow_eq_pow_iff_modEq.mp units_eq⟩

/-- The order survives passage to a field when its prime order is nonzero there. -/
theorem order_of_prime_geometric_sum {K : Type*} [Field K] {q : ℕ} [Fact q.Prime]
    (u : Kˣ) (away : (q : K) ≠ 0)
    (vanish : ∑ i ∈ Finset.range q, (u : K) ^ i = 0) : orderOf u = q := by
  apply orderOf_eq_prime
  · apply Units.ext
    change (u : K) ^ q = 1
    apply sub_eq_zero.mp
    simpa only [vanish, zero_mul] using (geom_sum_mul (u : K) q).symm
  · intro h
    subst u
    apply away
    simpa using vanish

noncomputable def coprimeOrders {G : Type*} [CommGroup G] : List G → Prop
  | [] => True
  | a :: xs => (orderOf a).Coprime (xs.map orderOf).prod ∧ coprimeOrders xs

theorem order_of_witness_product {G : Type*} [CommGroup G] (xs : List G)
    (separate : coprimeOrders xs) : orderOf xs.prod = (xs.map orderOf).prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨cop, tail⟩ := separate
    have ht := ih tail
    have cop' : (orderOf a).Coprime (orderOf xs.prod) := by rwa [ht]
    simpa only [List.prod_cons, List.map_cons, ht] using
      orderOf_mul_eq_mul_orderOf_of_coprime (show Commute a xs.prod from mul_comm _ _) cop'

/-- An integer coefficient identity can be verified before mapping to a residue
field. Every divisor of the order then uses the same exponent. -/
theorem common_exponent_of_integer_descent {R K : Type*} [CommRing R] [Field K]
    (p : ℕ) [ExpChar K p] (red : R →+* K) (b : R) (u : Kˣ)
    (image : red b = (u : K)) (s : Finset ℕ) (one_mem : 1 ∈ s)
    (H : Polynomial ℤ) (descent : orbitPolynomial b s = H.map (Int.castRingHom R)) :
    ∃ e ∈ s, ∀ d ∣ orderOf u, p ≡ e [MOD d] := by
  have coeffs : orbitPolynomial (u : K) s = H.map (Int.castRingHom K) := by
    rw [← image, ← map_orbitPolynomial red, descent, Polynomial.map_map]
    have same : red.comp (Int.castRingHom R) = Int.castRingHom K := Subsingleton.elim _ _
    rw [same]
  have stable : (orbitPolynomial (u : K) s).map (frobenius K p) =
      orbitPolynomial (u : K) s := by
    rw [coeffs, Polynomial.map_map]
    have same : (frobenius K p).comp (Int.castRingHom K) = Int.castRingHom K :=
      Subsingleton.elim _ _
    rw [same]
  obtain ⟨e, he, h⟩ := common_exponent_of_stable_product (frobenius K p) u s p
    one_mem (frobenius_def _ _ _) stable
  exact ⟨e, he, fun d hd => h.of_dvd hd⟩

theorem synchronized_witness_product {R K : Type*} [CommRing R] [Field K]
    (p : ℕ) [ExpChar K p] (red : R →+* K) (b : R) (us : List Kˣ)
    (image : red b = (us.prod : K)) (distinct_orders : coprimeOrders us)
    (s : Finset ℕ) (one_mem : 1 ∈ s) (H : Polynomial ℤ)
    (descent : orbitPolynomial b s = H.map (Int.castRingHom R)) :
    ∃ e ∈ s, p ≡ e [MOD (us.map orderOf).prod] := by
  obtain ⟨e, he, common⟩ :=
    common_exponent_of_integer_descent p red b us.prod image s one_mem H descent
  refine ⟨e, he, common _ ?_⟩
  simpa only [order_of_witness_product us distinct_orders] using
    (dvd_refl ((us.map orderOf).prod))

end A154258.FrobeniusDescent
