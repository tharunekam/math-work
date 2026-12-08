import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1
import Mathlib

namespace Erdos1052.BinaryLayers

private theorem odd_powers_mod {q x : Nat} (hone : 1 % q = 1)
    (hsquare : x ^ 2 % q = 1) (k : Nat) : x ^ (2 * k + 1) % q = x % q := by
  rw [Nat.pow_add_one, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (x ^ 2) k q,
    hsquare, Nat.one_pow, hone, Nat.one_mul, Nat.mod_mod]

theorem layer_of_residue {q e r : Nat} (hone : 1 % q = 1)
    (hsquare : r ^ 2 % q = 1) (hminus : (r + 1) % q = 0)
    (hbase : 2 ^ e % q = r) (k : Nat) : q ∣ 2 ^ (e * (2 * k + 1)) + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.pow_mul]
  have hsq : (2 ^ e) ^ 2 % q = 1 := by
    rw [Nat.pow_mod (2 ^ e) 2 q, hbase, hsquare]
  have hzero : (2 ^ e + 1) % q = 0 := by
    rw [Nat.add_mod, hbase, hone, hminus]
  exact (Nat.add_mod_eq_add_mod_right 1 (odd_powers_mod hone hsq k)).trans hzero

set_option exponentiation.threshold 50000 in
theorem three_additional_suppliers (k : Nat) :
    1211393 ∣ 2 ^ (43264 * (2 * k + 1)) + 1 ∧
    2768897 ∣ 2 ^ (43264 * (2 * k + 1)) + 1 ∧
    1619977217 ∣ 2 ^ (43264 * (2 * k + 1)) + 1 := by
  exact ⟨layer_of_residue (r := 1211392) rfl rfl rfl rfl k,
    layer_of_residue (r := 2768896) rfl rfl rfl rfl k,
    layer_of_residue (r := 1619977216) rfl rfl rfl rfl k⟩

theorem exclude_thirteen_squared {a : Nat} (h : ¬ 1211393 ∣ 2 ^ a + 1) :
    ¬ ∃ k, a = 43264 * (2 * k + 1) := by
  intro hex
  obtain ⟨k, hk⟩ := hex
  exact h (hk ▸ (three_additional_suppliers k).1)

end Erdos1052.BinaryLayers


namespace Erdos1052.BinaryPrimes

private theorem pow_binary {M : Type*} [Monoid M] (z : M) (n : ℕ) :
    z^n = npowBinRec n z := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [pow_succ, npowBinRec_succ, ih]

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (hp : ∀ p ∈ L, Nat.Prime p) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons p L ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp p List.mem_cons_self)).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hp r (List.mem_cons_of_mem p hr)) h))

private theorem lucas_factors (n : ℕ) (b : ZMod n) (L : List ℕ)
    (hs : L.prod = n-1)
    (hp : ∀ p ∈ L, Nat.Prime p)
    (hfull : npowBinRec (n-1) b = 1)
    (hshort : L.all (fun p => decide (npowBinRec ((n-1)/p) b ≠ 1)) = true) :
    n.Prime := by
  apply lucas_primality n b
  · rwa [pow_binary]
  · intro q hq hd
    rw [← hs] at hd
    have hmem := prime_mem_factors hq L hp hd
    rw [pow_binary]
    exact of_decide_eq_true (List.all_eq_true.mp hshort q hmem)


theorem prime_1211393 : Nat.Prime 1211393 := by
  apply lucas_factors 1211393 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 13, 13]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_2768897 : Nat.Prime 2768897 := by
  apply lucas_factors 2768897 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl <;> norm_num1
  · decide +kernel
  · decide +kernel

theorem prime_1619977217 : Nat.Prime 1619977217 := by
  apply lucas_factors 1619977217 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 13, 13, 23, 37]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num1
  · decide +kernel
  · decide +kernel

end Erdos1052.BinaryPrimes

namespace Erdos1052.BinaryRepeat

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1


theorem index_shape_of_169 {a m : ℕ} (hindex : a = 256*m) (hodd : m % 2 = 1)
    (hdiv : 169 ∣ m) : ∃ k, a = 43264 * (2*k+1) := by
  obtain ⟨b,hb⟩ := hdiv
  have hbOdd : b % 2 = 1 := by
    rw [hb, Nat.mul_mod, show (169 : ℕ) % 2 = 1 from rfl, Nat.one_mul, Nat.mod_mod] at hodd
    exact hodd
  have split := Nat.div_add_mod b 2
  rw [hbOdd] at split
  refine ⟨b/2,?_⟩
  calc a = 256 * (169 * b) := hindex.trans (congrArg (fun j : ℕ => 256*j) hb)
       _ = 43264 * b := (Nat.mul_assoc 256 169 b).symm
       _ = _ := congrArg (fun j : ℕ => 43264*j) split.symm

theorem repeated_three_of_index {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hfloor : ∀ q ∈ S, 128 ≤ q) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    {k : ℕ} (ha : padicValNat 2 n = 43264 * (2 * k + 1)) :
    1211393 ∈ S ∧ 2768897 ∈ S ∧ 1619977217 ∈ S := by
  have htwo := even_two_of_48 (n := n) (by omega : 48 ≤ padicValNat 2 n)
  have seed := ufac hn Nat.prime_two htwo
  rw [Nat.factorization_def n Nat.prime_two, ha] at seed
  obtain ⟨ha₁,ha₂,ha₃⟩ := Erdos1052.BinaryLayers.three_additional_suppliers k
  have mark {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hr : 3 ∣ 1+q)
      (hd : q ∣ 2 ^ (43264 * (2*k+1)) + 1) : q ∈ S :=
    mem_S_of_mod3_two hn hS hfloor h3 h5 hq hq2 hq5
      (odd_dvd_of_two_mul hq hq2 (hd.trans seed)) hr
  exact ⟨mark BinaryPrimes.prime_1211393 (by decide) (by decide) (by decide) ha₁,
    mark BinaryPrimes.prime_2768897 (by decide) (by decide) (by decide) ha₂,
    mark BinaryPrimes.prime_1619977217 (by decide) (by decide) (by decide) ha₃⟩

theorem seven_repeats_of_index {n m : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hfloor : ∀ q ∈ S, 128 ≤ q) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (marked : ({13313,39937,1238926361552897,
      93461639715357977769163558199606896584051237541638188580280321} : Finset ℕ) ⊆ S)
    (hindex : padicValNat 2 n = 256*m) (hodd : m % 2 = 1) (hdiv : 169 ∣ m) :
    7 ≤ S.card := by
  obtain ⟨k,ha⟩ := index_shape_of_169 hindex hodd hdiv
  obtain ⟨h₁,h₂,h₃⟩ := repeated_three_of_index hn hS hfloor h3 h5 ha
  let T : Finset ℕ := {1211393,2768897,1619977217,13313,39937,1238926361552897,
      93461639715357977769163558199606896584051237541638188580280321}
  have hT : T ⊆ S := Finset.insert_subset h₁ (Finset.insert_subset h₂ (Finset.insert_subset h₃ marked))
  have hc : T.card = 7 := by decide +kernel
  simpa only [hc] using Finset.card_le_card hT

end Erdos1052.BinaryRepeat

#print axioms Erdos1052.BinaryRepeat.repeated_three_of_index
#print axioms Erdos1052.BinaryRepeat.seven_repeats_of_index
