import Mathlib

namespace Erdos132.FinitePrimeProfile

open Polynomial
open scoped BigOperators
noncomputable section

/-- The unique integral remainder modulo the monic minimal polynomial
is a complete equality certificate at the chosen real algebraic integer. -/
theorem remainder_eq_iff (θ : ℝ) (hθ : IsIntegral ℤ θ) (p q : ℤ[X]) :
    p %ₘ minpoly ℤ θ = q %ₘ minpoly ℤ θ ↔ aeval θ p = aeval θ q := by
  constructor
  · intro h
    simpa only [minpoly.aeval_modByMonic_minpoly] using
      congrArg (fun r : ℤ[X] => aeval θ r) h
  · intro h
    apply Polynomial.modByMonic_eq_of_dvd_sub (minpoly.monic hθ)
    apply (minpoly.isIntegrallyClosed_dvd_iff hθ (p - q)).mp
    rw [map_sub, h, sub_self]

def code (θ : ℝ) (p : ℤ[X]) : Fin (minpoly ℤ θ).natDegree → ℤ :=
  fun k => (p %ₘ minpoly ℤ θ).coeff k

/-- The certificate has exactly d integer entries, with d the degree
of the minimal polynomial. No unbounded polynomial equality is needed. -/
theorem code_eq_iff (θ : ℝ) (hθ : IsIntegral ℤ θ) (p q : ℤ[X]) :
    code θ p = code θ q ↔ aeval θ p = aeval θ q := by
  constructor
  · intro h
    have hp : (∑ k : Fin (minpoly ℤ θ).natDegree, monomial k (code θ p k)) =
        p %ₘ minpoly ℤ θ :=
      Polynomial.sum_modByMonic_coeff (p := p) (minpoly.monic hθ)
        Polynomial.degree_le_natDegree
    have hq : (∑ k : Fin (minpoly ℤ θ).natDegree, monomial k (code θ q k)) =
        q %ₘ minpoly ℤ θ :=
      Polynomial.sum_modByMonic_coeff (p := q) (minpoly.monic hθ)
        Polynomial.degree_le_natDegree
    apply (remainder_eq_iff θ hθ p q).mp
    calc
      p %ₘ minpoly ℤ θ = _ := hp.symm
      _ = (∑ k : Fin (minpoly ℤ θ).natDegree, monomial k (code θ q k)) := by rw [h]
      _ = _ := hq
  · intro h
    have hr := (remainder_eq_iff θ hθ p q).mpr h
    funext k
    exact congrArg (fun r : ℤ[X] => r.coeff k) hr

def residueCode (θ : ℝ) (m : ℕ) (p : ℤ[X]) :
    Fin (minpoly ℤ θ).natDegree → ZMod m :=
  fun k => (code θ p k : ZMod m)

/-- Every finite family of polynomial labels has an explicit threshold above
which ALL natural moduli preserve evaluation equality. Primality is not
required for this separation statement. -/
theorem eventual_residue_profile {I : Type*} [Fintype I]
    (θ : ℝ) (hθ : IsIntegral ℤ θ) (P : I → ℤ[X]) :
    ∃ threshold : ℕ, ∀ m : ℕ, threshold ≤ m →
      ∀ i j : I, residueCode θ m (P i) = residueCode θ m (P j) ↔
        aeval θ (P i) = aeval θ (P j) := by
  classical
  let F : I × I × Fin (minpoly ℤ θ).natDegree → ℕ := fun u =>
    (code θ (P u.2.1) u.2.2 - code θ (P u.1) u.2.2).natAbs
  let B : ℕ := ∑ u, F u
  refine ⟨B + 1, ?_⟩
  intro m hmB i j
  rw [← code_eq_iff θ hθ (P i) (P j)]
  constructor
  · intro h
    funext k
    have hk : (code θ (P j) k - code θ (P i) k).natAbs ≤ B := by
      change F (i,j,k) ≤ ∑ u, F u
      exact Finset.single_le_sum (f := F) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (i,j,k))
    have hd : (m : ℤ) ∣ code θ (P j) k - code θ (P i) k :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp (congrFun h k)
    have hlt : (code θ (P j) k - code θ (P i) k).natAbs < (m : ℤ).natAbs := by
      simpa using (lt_of_le_of_lt hk (lt_of_lt_of_le (Nat.lt_succ_self B) hmB))
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt)).symm
  · intro h
    funext k
    exact congrArg (fun a : ℤ => (a : ZMod m)) (congrFun h k)

/-- In particular one can choose an arbitrarily large prime modulus. The
threshold depends on the finite family, so this does not bound the modulus
uniformly in the number of sites. -/
theorem finite_prime_profile {I : Type*} [Fintype I]
    (θ : ℝ) (hθ : IsIntegral ℤ θ) (P : I → ℤ[X]) (lower : ℕ) :
    ∃ m : ℕ, lower ≤ m ∧ Nat.Prime m ∧
      ∀ i j : I, residueCode θ m (P i) = residueCode θ m (P j) ↔
        aeval θ (P i) = aeval θ (P j) := by
  obtain ⟨B, hB⟩ := eventual_residue_profile θ hθ P
  obtain ⟨m, hm, hmprime⟩ := Nat.exists_infinite_primes (max lower B)
  exact ⟨m, (le_max_left lower B).trans hm, hmprime,
    hB m ((le_max_right lower B).trans hm)⟩

def squaredLabel {V : Type*} (N : V → Fin 2 → ℤ[X]) (e : V × V) : ℤ[X] :=
  (N e.1 0 - N e.2 0)^2 + (N e.1 1 - N e.2 1)^2

/-- For a monogenic integer-polynomial placement, one arbitrarily large
prime preserves the entire squared-distance partition. In particular,
diagonal labels remain distinct from nonzero realized distances. -/
theorem finite_prime_squared_profile {V : Type*} [Fintype V]
    (θ : ℝ) (hθ : IsIntegral ℤ θ) (N : V → Fin 2 → ℤ[X]) (lower : ℕ) :
    ∃ m : ℕ, lower ≤ m ∧ Nat.Prime m ∧
      ∀ i j k l : V,
        residueCode θ m (squaredLabel N (i,j)) =
          residueCode θ m (squaredLabel N (k,l)) ↔
        (aeval θ (N i 0) - aeval θ (N j 0))^2 +
          (aeval θ (N i 1) - aeval θ (N j 1))^2 =
        (aeval θ (N k 0) - aeval θ (N l 0))^2 +
          (aeval θ (N k 1) - aeval θ (N l 1))^2 := by
  obtain ⟨m,hm,hprime,h⟩ := finite_prime_profile θ hθ (squaredLabel N) lower
  refine ⟨m,hm,hprime,?_⟩
  intro i j k l
  simpa only [squaredLabel,map_add,map_sub,map_pow] using h (i,j) (k,l)

end
end Erdos132.FinitePrimeProfile

#print axioms Erdos132.FinitePrimeProfile.remainder_eq_iff
#print axioms Erdos132.FinitePrimeProfile.code_eq_iff
#print axioms Erdos132.FinitePrimeProfile.eventual_residue_profile
#print axioms Erdos132.FinitePrimeProfile.finite_prime_profile
#print axioms Erdos132.FinitePrimeProfile.finite_prime_squared_profile
