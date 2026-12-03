import Mathlib

namespace W07Niko

open scoped BigOperators

theorem degree_sum_from_active_inactive {I : Type*} [Fintype I] [DecidableEq I]
    (active : Finset I) (d b e : I → ℕ) (p : ℕ)
    (ha : ∀ i ∈ active, d i + b i ≤ p)
    (hi : ∀ i ∉ active, d i ≤ p + e i)
    (balance : (∑ i ∈ active, b i) = ∑ i ∈ Finset.univ \ active, e i) :
    ∑ i, d i ≤ Fintype.card I * p := by
  classical
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    show d i + (if i ∈ active then b i else 0) ≤
      p + (if i ∈ active then 0 else e i) from by
        by_cases h : i ∈ active
        · simpa [h] using ha i h
        · simpa [h] using hi i h)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at total
  have hb : (∑ i, if i ∈ active then b i else 0) = ∑ i ∈ active, b i := by
    simp
  have he : (∑ i, if i ∈ active then 0 else e i) =
      ∑ i ∈ Finset.univ \ active, e i := by
    calc
      _ = ∑ i, if i ∉ active then e i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i ∈ active <;> simp [h]
      _ = _ := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp
  rw [hb, he, ← balance] at total
  omega

theorem circumference_from_degree_and_incidence
    (m δ c unionSize : ℕ) (hm : 0 < m) (d z : Fin m → ℕ)
    (degree : ∀ i, δ ≤ d i + z i)
    (outside : (∑ i, d i) ≤ m * (m - 1))
    (packing : (∑ i, z i) + unionSize ≤ c)
    (inside_union : ∀ i, z i ≤ unionSize) :
    ((m : ℝ) + 1) * ((δ : ℝ) + 1 - m) ≤ c := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    norm_num
  have degreeR (i : Fin m) : (δ : ℝ) ≤ (d i : ℝ) + (z i : ℝ) := by
    exact_mod_cast degree i
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => degreeR i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at total
  have outsideR : (∑ i, (d i : ℝ)) ≤ (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast outside
  rw [hsub] at outsideR
  have packingR : (∑ i, (z i : ℝ)) + unionSize ≤ c := by
    exact_mod_cast packing
  have memberR (i : Fin m) : (z i : ℝ) ≤ unionSize := by
    exact_mod_cast inside_union i
  have unionR := Finset.sum_le_sum (s := Finset.univ) (fun i _ => memberR i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at unionR
  have support_lower : (δ : ℝ) + 1 - m ≤ unionSize := by
    nlinarith
  nlinarith

end W07Niko
