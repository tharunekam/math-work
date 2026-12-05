module
public import FleetResearch.W104.A401119.MersenneOmittedValue
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace A401119.MersenneSlopes
open scoped BigOperators
open Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- In a field with more than two elements the unique value omitted by an injection
of the multiplicative group into the field is the negative of its value sum. -/
theorem omitted_value (hq : 2 < Fintype.card K) (s : Kˣ → K) (hs : Function.Injective s) :
    ∀ x : Kˣ, s x ≠ -∑ u : Kˣ, s u := by
  classical
  have hsize : Fintype.card Kˣ+1=Fintype.card K := by
    rw [Fintype.card_units]
    omega
  have h := MersenneOmittedValue.missed_sum s hs hsize
  have ht : (∑ x : K, x) = 0 := by
    simpa only [pow_one] using FiniteField.sum_pow_lt_card_sub_one K 1 (by omega)
  simpa only [ht,zero_sub] using h

/-- The slope of the binary partial trace, in power-sum form on nonzero tags. -/
def slope (k : ℕ) (u : Kˣ) : K := ∑ i ∈ Finset.range k, (u : K)^(2^i-1)

theorem slope_sum {k m : ℕ} (hk : 0<k) (hkm : k≤m) (hcard : Fintype.card K=2^m) :
    (∑ u : Kˣ, slope k u) = -1 := by
  classical
  unfold slope
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.pow_zero, Nat.sub_self]
    rw [FiniteField.sum_pow_units K 0]
    simp
  · intro i hi hi0
    have hle : i<m := lt_of_lt_of_le (Finset.mem_range.mp hi) hkm
    have hpow : 2^i < 2^m := Nat.pow_lt_pow_right (by decide) hle
    have hpos : 1 < 2^i := Nat.one_lt_two_pow hi0
    rw [FiniteField.sum_pow_units K (2^i-1), if_neg]
    intro hd
    have hle' := Nat.le_of_dvd (by omega : 0<2^i-1) hd
    omega
  · intro h; exact False.elim (h (Finset.mem_range.mpr hk))

theorem short_run_has_collision [CharP K 2] {k m : ℕ} (hodd : Odd k) (hk : 0<k)
    (hkm : k≤m) (hcard : Fintype.card K=2^m) (hq : 2<Fintype.card K) :
    ¬ Function.Injective (slope (K:=K) k) := by
  intro hi
  have h := omitted_value hq _ hi (1:Kˣ)
  rw [slope_sum hk hkm hcard, neg_neg] at h
  apply h
  obtain ⟨t, rfl⟩ := hodd
  simp [slope, Nat.cast_add, Nat.cast_mul, CharTwo.two_eq_zero]

#print axioms omitted_value
#print axioms slope_sum
#print axioms short_run_has_collision
end A401119.MersenneSlopes
