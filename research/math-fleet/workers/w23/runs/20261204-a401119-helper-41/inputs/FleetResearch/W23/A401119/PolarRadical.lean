import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

open Polynomial

theorem canonical_pow_full {n : ℕ} (hn : 0 < n) (x : GaloisField 2 n) :
    x ^ (2 ^ n) = x := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  simpa only [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn.ne'] using
    (FiniteField.pow_card x)

theorem nonzero_fixed_power_iff {K : Type*} [Field K] (x : K) (hx : x ≠ 0)
    (k : ℕ) (hk : 0 < k) : x ^ k = x ↔ x ^ (k - 1) = 1 := by
  have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel hk
  constructor
  · intro h
    apply mul_right_cancel₀ hx
    rw [← pow_succ, hsucc, h, one_mul]
  · intro h
    calc
      x ^ k = x ^ (k - 1) * x := by rw [← pow_succ, hsucc]
      _ = x := by rw [h, one_mul]

theorem canonical_fixed_frobenius_gcd {n : ℕ} (hn : 0 < n) (k : ℕ)
    (x : GaloisField 2 n) : x ^ (2 ^ k) = x ↔ x ^ (2 ^ n.gcd k) = x := by
  by_cases hx : x = 0
  · simp [hx]
  have hm := (nonzero_fixed_power_iff x hx _ (pow_pos (by decide) n)).mp
    (canonical_pow_full hn x)
  rw [nonzero_fixed_power_iff x hx _ (pow_pos (by decide) k),
    nonzero_fixed_power_iff x hx _ (pow_pos (by decide) (n.gcd k))]
  rw [← Nat.pow_sub_one_gcd_pow_sub_one]
  exact ⟨fun h => pow_gcd_eq_one.mpr ⟨hm,h⟩, fun h => (pow_gcd_eq_one.mp h).2⟩

theorem fixed_power_root_count {K : Type*} [Field K] (s : ℕ) (hs : 1 < s) :
    Set.ncard {x : K | x ^ s = x} ≤ s := by
  let p : K[X] := X ^ s - X
  have hp : p ≠ 0 := by
    intro h
    have heq : (X : K[X]) ^ s = X := sub_eq_zero.mp h
    have hd := congrArg Polynomial.natDegree heq
    simp only [natDegree_X_pow, natDegree_X] at hd
    omega
  have hset : {x : K | x ^ s = x} = p.rootSet K := by
    ext x
    rw [Polynomial.mem_rootSet_of_ne hp]
    simp [p,sub_eq_zero]
  rw [hset]
  apply (p.ncard_rootSet_le K).trans
  apply (Polynomial.natDegree_sub_le _ _).trans
  rw [natDegree_X_pow, natDegree_X, max_le_iff]
  exact ⟨le_rfl, by omega⟩

theorem fixed_frobenius_ncard_le {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Set.ncard {x : GaloisField 2 n | x ^ (2 ^ k) = x} ≤ 2 ^ n.gcd k := by
  have hset : {x : GaloisField 2 n | x ^ (2 ^ k) = x} =
      {x : GaloisField 2 n | x ^ (2 ^ n.gcd k) = x} :=
    Set.ext fun x => canonical_fixed_frobenius_gcd hn k x
  rw [hset]
  apply fixed_power_root_count
  exact Nat.one_lt_pow (Nat.gcd_pos_of_pos_left k hn).ne' (by decide)

theorem polar_coefficient_zero_fixed {m j : ℕ} (hm : 0 < m) (hj : j ≤ m)
    (u : GaloisField 2 m) (h : u ^ (2 ^ j) + u ^ (2 ^ (m-j)) = 0) :
    u ^ (2 ^ (j+j)) = u := by
  have heq := CharTwo.add_eq_zero.mp h
  calc
    u ^ (2 ^ (j+j)) = (u ^ (2 ^ j)) ^ (2 ^ j) := by rw [← pow_mul, ← pow_add]
    _ = (u ^ (2 ^ (m-j))) ^ (2 ^ j) := congrArg (fun z : GaloisField 2 m => z ^ (2 ^ j)) heq
    _ = u ^ (2 ^ m) := by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hj]
    _ = u := canonical_pow_full hm u

theorem polar_coefficient_zero_ncard_le {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    Set.ncard {u : GaloisField 2 m | u ^ (2 ^ j) + u ^ (2 ^ (m-j)) = 0} ≤
      2 ^ m.gcd (j+j) := by
  apply (Set.ncard_le_ncard _).trans (fixed_frobenius_ncard_le hm (j+j))
  intro u hu
  exact polar_coefficient_zero_fixed hm hj u hu

end MathFleet.W23.A401119
