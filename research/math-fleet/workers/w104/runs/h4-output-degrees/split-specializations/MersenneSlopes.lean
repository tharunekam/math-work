module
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
  let e : Kˣ ↪ K := ⟨s,hs⟩
  let V := (Finset.univ : Finset Kˣ).map e
  have hc : Vᶜ.card = 1 := by
    rw [Finset.card_compl]
    simp only [V, Finset.card_map, Finset.card_univ, Fintype.card_units]
    omega
  obtain ⟨c, hsingle⟩ := Finset.card_eq_one.mp hc
  have ht : (∑ x : K, x) = 0 := by
    simpa only [pow_one] using FiniteField.sum_pow_lt_card_sub_one K 1 (by omega)
  have hv : (∑ x ∈ V, x) = ∑ u : Kˣ, s u := by
    simp [V,e]
  have H := Finset.sum_add_sum_compl V (fun v : K => v)
  rw [hsingle, Finset.sum_singleton, hv, ht] at H
  have heq : c= -∑ u : Kˣ, s u := eq_neg_of_add_eq_zero_right H
  intro u hu
  have hmem : s u ∈ V := by exact Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
  have hcnot : c ∉ V := by
    have : c∈Vᶜ := by rw [hsingle]; simp
    exact Finset.mem_compl.mp this
  exact hcnot (by rwa [heq, ← hu])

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
