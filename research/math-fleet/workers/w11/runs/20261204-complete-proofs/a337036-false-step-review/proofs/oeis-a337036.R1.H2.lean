import OMAReductions.R_oeis_a337036_R1

/-!
Refutation of the second A337036 conjecture.

Credit for the explicit three-prime counterexample and the divisor/participant
bounds: @renatocastro33, canonical proofs/oeis-a337036.lean at
f821b6aec5d23c700cd82c18e23908f4a8f1167e.  That accepted proof refutes the
root conjunction through its first conjunct.  Here the same witness is used
with new exact cardinality calculations to refute the distinct second
conjecture: its participant set has four elements, among eight divisors.

Source: https://oeis.org/A337036
-/

namespace MathFleetW11.A337036H2

open OMA.S_oeis_a337036

def m : ℕ := 54101 * 56503 * 69709

def S : Finset ℕ := {1, 54101, 56503, 69709, 3056868803, 3771326609, 3938767627, 213091267388327}

theorem mem_S (d : ℕ) : d ∈ m.divisors ↔ d ∈ S := by
  have p1 : Nat.Prime 54101 := by norm_num
  have p2 : Nat.Prime 56503 := by norm_num
  have p3 : Nat.Prime 69709 := by norm_num
  constructor
  · intro h
    have hd : d ∣ 54101 * 56503 * 69709 := Nat.dvd_of_mem_divisors h
    obtain ⟨u, c, hu, hc, rfl⟩ := (Nat.dvd_mul).mp hd
    obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.dvd_mul).mp hu
    rcases (Nat.dvd_prime p1).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime p2).mp hb with rfl | rfl <;>
      rcases (Nat.dvd_prime p3).mp hc with rfl | rfl <;> decide +kernel
  · intro h
    rw [Nat.mem_divisors]
    refine ⟨?_, by norm_num [m]⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [m]

theorem only : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x ^ 3 + y ^ 3 + z ^ 3 = w ^ 3 →
    x ≤ 69709 ∧ y ≤ 69709 ∧ z ≤ 69709 ∧ w ≤ 69709 := by decide +kernel

theorem le_of_mem (d : ℕ) (h : d ∈ U m) : d ≤ 69709 := by
  unfold U at h
  rw [Finset.mem_filter] at h
  obtain ⟨-, x, hx, y, hy, z, hz, w, hw, e, hor⟩ := h
  rw [mem_S] at hx hy hz hw
  obtain ⟨b1, b2, b3, b4⟩ := only x hx y hy z hz w hw e
  rcases hor with rfl | rfl | rfl | rfl <;> assumption

theorem mem_of_le (d : ℕ) (h : d ∈ m.divisors) (hle : d ≤ 69709) : d ∈ U m := by
  unfold U
  rw [Finset.mem_filter]
  refine ⟨h, 1, (mem_S 1).mpr (by decide), 54101, (mem_S _).mpr (by decide), 56503,
    (mem_S _).mpr (by decide), 69709, (mem_S _).mpr (by decide), by norm_num, ?_⟩
  rw [mem_S] at h
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem term : IsTerm m := by
  refine ⟨⟨1, mem_of_le 1 ((mem_S 1).mpr (by decide)) (by norm_num)⟩, ?_, ?_⟩
  · intro h
    have hm : m ∈ m.divisors := Nat.mem_divisors_self m (by norm_num [m])
    rw [← h] at hm
    have := le_of_mem m hm
    norm_num [m] at this
  · intro d hd e he hle
    exact mem_of_le e he (hle.trans (le_of_mem d hd))


theorem divisor_card : m.divisors.card = 8 := by
  have h : m.divisors = S := by
    ext d
    exact mem_S d
  rw [h]
  decide +kernel

theorem participant_card : (U m).card = 4 := by
  have h : U m = S.filter (fun d => d ≤ 69709) := by
    ext d
    rw [Finset.mem_filter]
    constructor
    · intro hd
      exact ⟨(mem_S d).mp (Finset.mem_filter.mp hd).1, le_of_mem d hd⟩
    · intro hd
      exact mem_of_le d ((mem_S d).mpr hd.1) hd.2
  rw [h]
  decide +kernel

end MathFleetW11.A337036H2

theorem OMA.disproof : ¬ (OMA.R_oeis_a337036_R1.H2) := by
  intro h
  have hc := h MathFleetW11.A337036H2.m MathFleetW11.A337036H2.term
  have hd := MathFleetW11.A337036H2.divisor_card
  have hu := MathFleetW11.A337036H2.participant_card
  omega
