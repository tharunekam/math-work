import Lower
import DenseParity

namespace W01MO364725.DenseTwice

open OMA.S_mo_364725 W01MO364725.Dense W01MO364725.GeneralExpansion
open W01MO364725.Stopping W01MO364725.DenseParity

/-- The complete ridge extension exists when at most twice the outside-vertex
count of a ridge is missing, in every positive dimension. -/
theorem twice_dense_extension {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hn : 0 < n) (hX : IsComplex X) (hd : HasDim X n)
    (hv : ∀ v : Fin m, {v} ∈ X) (ha : Acyclic X)
    (hbound : (missing X n).card ≤ 2 * (m - n)) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card = n → s ∈ Y := by
  classical
  by_cases hdim : n = 1
  · subst n
    refine ⟨X, Finset.Subset.rfl, hX, hd, ha, ?_⟩
    intro s hs
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs
    exact hv v
  have hn2 : 2 ≤ n := by omega
  let S := Finset.univ.filter (fun Y : Finset (Finset (Fin m)) =>
    X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have hinit : X ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hX, hd, ha⟩
  obtain ⟨Y, hy, hmax⟩ := Finset.exists_max_image S Finset.card ⟨X, hinit⟩
  obtain ⟨hXY, hY, hyd, hya⟩ := (Finset.mem_filter.mp hy).2
  have hstrict (Z : Finset (Finset (Fin m))) (hs : Y ⊂ Z)
      (hc : IsComplex Z) (hz : HasDim Z n) (haZ : Acyclic Z) : False := by
    have hzS : Z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hXY.trans (Finset.ssubset_iff_subset_ne.mp hs).1, hc, hz, haZ⟩
    exact (not_le_of_gt (Finset.card_lt_card hs)) (hmax Z hzS)
  have hsub : missing Y n ⊆ missing X n := by
    intro t ht
    obtain ⟨hu, hc, hy⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hu, hc, fun hx => hy (hXY hx)⟩
  have hle := (Finset.card_le_card hsub).trans hbound
  have hlower := lower_face_of_maximal hn2 hY hyd hya hle hstrict
  have hstop : Stops (missing Y n) := by
    intro s hs v hvs
    obtain ⟨_, hsc, hsm⟩ := Finset.mem_filter.mp hs
    by_contra hno
    have hother (t : Finset (Fin m)) (hts : t ⊆ insert v s) (htc : t.card = n) (hne : t ≠ s) :
        t ∈ Y := by
      by_contra hmiss
      exact hno ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htc, hmiss⟩, hne, hts⟩
    obtain ⟨hss, hc, hzd, hza, _, _⟩ := expand_missing_ridge hY hyd hya hn2 hsc hsm hvs hother
    exact hstrict _ hss hc hzd hza
  refine ⟨Y, hXY, hY, hyd, hya, ?_⟩
  intro e he
  by_contra hmiss
  obtain ⟨T, hT, hodd⟩ := exists_odd_missing_coface hn2 hya hlower he hmiss
  exact even_incidence (fun t ht => (Finset.mem_filter.mp ht).2.1) hstop hle hT hodd

end W01MO364725.DenseTwice
