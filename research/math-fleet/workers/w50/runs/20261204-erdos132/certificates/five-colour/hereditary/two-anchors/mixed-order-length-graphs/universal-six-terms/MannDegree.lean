import MannBuckets
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.Nat.Totient

/-! The relative power-basis bound in Mann's argument. All degree bounds are
proved inside the given characteristic-zero field, even if it is transcendental. -/

open Polynomial IntermediateField
open scoped IntermediateField

namespace Erdos132.Mann

private theorem integral_of_power {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n : ℕ} {z : K} (n0 : 0 < n) (h : z ^ n = 1) : IsIntegral F z := by
  use X ^ n - 1
  constructor
  · exact monic_X_pow_sub_C 1 n0.ne'
  · simp only [eval₂_sub, eval₂_X_pow, eval₂_one, h, sub_self]

private theorem rat_degree {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {z : K} (n0 : 0 < n) (h : IsPrimitiveRoot z n) :
    (minpoly ℚ z).natDegree = n.totient := by
  letI : NeZero (n : ℚ) := ⟨by exact_mod_cast n0.ne'⟩
  rw [← h.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat n0),
    natDegree_cyclotomic]

/-- The primitive root has degree at least φ(N)/φ(N/p) over the field of
its p-th power. Only the inequality is needed for the residue argument. -/
theorem degree_product {K : Type*} [Field K] [CharZero K]
    {n p : ℕ} {z : K} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n)
    (h : IsPrimitiveRoot z n) :
    n.totient ≤ (n / p).totient * (minpoly (ℚ⟮z ^ p⟯) z).natDegree := by
  let F := ℚ⟮z ^ p⟯
  let G := F⟮z⟯
  have hm : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
  have sm := h.pow_of_dvd hp.ne_zero hd
  have intF : IsIntegral ℚ (z ^ p) := integral_of_power hm sm.pow_eq_one
  have intG : IsIntegral F z := integral_of_power hn h.pow_eq_one
  letI : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional intF
  letI : FiniteDimensional F G := IntermediateField.adjoin.finiteDimensional intG
  letI : FiniteDimensional ℚ G := Module.Finite.trans F G
  have fdim : Module.finrank ℚ F = (n / p).totient :=
    (IntermediateField.adjoin.finrank intF).trans (rat_degree hm sm)
  have gdim : Module.finrank F G = (minpoly F z).natDegree :=
    IntermediateField.adjoin.finrank intG
  let y : G := ⟨z, IntermediateField.mem_adjoin_simple_self F z⟩
  have hy : IsPrimitiveRoot y n := by
    constructor
    · apply Subtype.ext
      exact h.pow_eq_one
    · intro k hk
      exact h.dvd_of_pow_eq_one k (congrArg Subtype.val hk)
  have li := (linearIndependent_pow (K := ℚ) y).fintype_card_le_finrank
  rw [Fintype.card_fin, rat_degree hn hy, ← Module.finrank_mul_finrank ℚ F G,
    fdim, gdim] at li
  exact li

/-- The full p powers are independent at a repeated prime. The initial p−1
powers are always independent, including in the squarefree case. -/
theorem residue_powers {K : Type*} [Field K] [CharZero K]
    {n p : ℕ} {z : K} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n)
    (h : IsPrimitiveRoot z n) :
    LinearIndependent (ℚ⟮z ^ p⟯) (fun i : Fin (if p ∣ n / p then p else p-1) =>
      z ^ i.val) := by
  let m := n / p
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
  have prod : p * m = n := Nat.mul_div_cancel' hd
  have e : n.totient = (if p ∣ m then p else p-1) * m.totient := by
    conv_lhs => rw [← prod]
    by_cases d : p ∣ m
    · simpa [d] using Nat.totient_mul_of_prime_of_dvd hp d
    · simpa [d] using Nat.totient_mul_of_prime_of_not_dvd hp d
  have b := degree_product hn hp hd h
  change n.totient ≤ m.totient * _ at b
  rw [e, Nat.mul_comm m.totient] at b
  have d : (if p ∣ m then p else p-1) ≤ (minpoly (ℚ⟮z ^ p⟯) z).natDegree :=
    le_of_not_gt fun bad => (Nat.not_lt.mpr b)
      (Nat.mul_lt_mul_of_pos_right bad (Nat.totient_pos.mpr hm))
  let f (i : Fin (if p ∣ m then p else p-1)) : Fin (minpoly (ℚ⟮z ^ p⟯) z).natDegree :=
    ⟨i.val, lt_of_lt_of_le i.isLt d⟩
  exact (linearIndependent_pow (K := ℚ⟮z ^ p⟯) z).comp f
    (fun _ _ eq => Fin.ext (congrArg Fin.val eq))

end Erdos132.Mann

#print axioms Erdos132.Mann.degree_product
#print axioms Erdos132.Mann.residue_powers
