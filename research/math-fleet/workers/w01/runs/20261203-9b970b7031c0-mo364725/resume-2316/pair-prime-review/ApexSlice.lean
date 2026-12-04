import OMAReductions.R_mo_364725_R1

namespace W01MO364725.PairPrime

open OMA.S_mo_364725 OMA.R_mo_364725_R1

/-- Coefficients of the single oriented simplex in the canonical increasing vertex order. -/
def unitChain {m : ℕ} (t : Finset (Fin m)) (s : Finset (Fin m)) : ℤ :=
  if t = s then 1 else 0

/-- The boundary after applying an integer weight to each facet of an oriented simplex. -/
def interface {m : ℕ} (weight : Finset (Fin m) → ℤ) (simplex row : Finset (Fin m)) : ℤ :=
  bd (fun s => weight s * bd (unitChain simplex) s) row

private theorem unique_nonapex_facet {m : ℕ} (v : Fin m) (t s : Finset (Fin m))
    (ht : v ∉ t) (hs : v ∉ s) (h : bd (unitChain (insert v t)) s ≠ 0) : s = t := by
  obtain ⟨hin, hc⟩ := bd_unit_support h
  have hsub : s ⊆ t := by
    intro a ha
    rcases Finset.mem_insert.mp (hin ha) with h | h
    · exact False.elim (hs (h ▸ ha))
    · exact h
  rw [Finset.card_insert_of_notMem ht] at hc
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- The exact interface slice in the original chain boundary, including the column's orientation
    for any apex position in the increasing order. No dimension or color restriction is needed. -/
theorem apex_slice {m : ℕ} (v : Fin m) (t r : Finset (Fin m))
    (ht : v ∉ t) (hr : v ∉ r) (weight : Finset (Fin m) → ℤ) :
    interface weight (insert v t) r =
      (weight t - weight (insert v r)) * sgn (insert v t) v * bd (unitChain t) r := by
  classical
  let b := bd (unitChain (insert v t))
  let w := weight (insert v r)
  let k := (weight t - w) * b t
  have local_eq (u : Fin m) :
      weight (insert u r) * b (insert u r) =
        w * b (insert u r) + k * unitChain t (insert u r) := by
    by_cases same : insert u r = t
    · rw [same]
      simp only [unitChain, if_true, mul_one]
      dsimp only [k]
      ring
    · have hdelta : unitChain t (insert u r) = 0 := by simp [unitChain, Ne.symm same]
      rw [hdelta, mul_zero, add_zero]
      by_cases huv : u = v
      · subst u; rfl
      · have hs : v ∉ insert u r := by simp [Finset.mem_insert, Ne.symm huv, hr]
        have zero : b (insert u r) = 0 := by
          by_contra nonzero
          exact same (unique_nonapex_facet v t _ ht hs nonzero)
        rw [zero, mul_zero, mul_zero]
  have decomp : bd (fun s => weight s * b s) r = w * bd b r + k * bd (unitChain t) r := by
    simp only [bd, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [local_eq u]
    ring
  have hz : bd b r = 0 := bd_bd _ _
  have hbt : b t = sgn (insert v t) v := bd_unit_insert t ht
  change bd (fun s => weight s * b s) r = _
  rw [decomp, hz, mul_zero, zero_add]
  dsimp only [k,w]
  rw [hbt]

/-- Reorienting the input column with apex first gives the two signed boundary blocks
    used in the field-rank comparison. -/
theorem apex_first {m : ℕ} (v : Fin m) (t r : Finset (Fin m))
    (ht : v ∉ t) (hr : v ∉ r) (weight : Finset (Fin m) → ℤ) :
    sgn (insert v t) v * interface weight (insert v t) r =
      (weight t - weight (insert v r)) * bd (unitChain t) r := by
  rw [apex_slice v t r ht hr weight]
  have hh := sgn_square (insert v t) v
  calc
    _ = (sgn (insert v t) v * sgn (insert v t) v) *
      ((weight t - weight (insert v r)) * bd (unitChain t) r) := by ring
    _ = _ := by rw [hh, one_mul]

theorem colored_slice_blocks {m : ℕ} (v : Fin m) (t r : Finset (Fin m))
    (ht : v ∉ t) (hr : v ∉ r) (red : Finset (Fin m) → Bool) :
    sgn (insert v t) v * interface (fun s => if red s then 1 else 0) (insert v t) r =
      if red t = red (insert v r) then 0
      else if red t then bd (unitChain t) r else -bd (unitChain t) r := by
  rw [apex_first v t r ht hr]
  cases ht' : red t <;> cases hr' : red (insert v r) <;> simp

#print axioms apex_slice
#print axioms apex_first
#print axioms colored_slice_blocks
end W01MO364725.PairPrime
