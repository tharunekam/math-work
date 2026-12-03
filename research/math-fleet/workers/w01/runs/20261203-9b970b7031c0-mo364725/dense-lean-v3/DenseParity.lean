import Dense
import Mathlib.Data.ZMod.Basic

namespace W01MO364725.DenseParity

open OMA.S_mo_364725 OMA.R_mo_364725_R1 W01MO364725.Dense

/-- Relabel a pair (facet, outside vertex) by its coface and the vertex removed. -/
theorem sum_face_pairs {m : ℕ} (F : Finset (Fin m) → Fin m → ZMod 2) :
    (∑ t : Finset (Fin m), ∑ v ∈ Finset.univ \ t, F t v) =
    ∑ s : Finset (Fin m), ∑ v ∈ s, F (s.erase v) v := by
  classical
  have left (t : Finset (Fin m)) : (∑ v ∈ Finset.univ \ t, F t v) =
      ∑ v : Fin m, if v ∈ t then 0 else F t v := by
    have heq : Finset.univ \ t = Finset.univ.filter (fun v => v ∉ t) := by ext; simp
    rw [heq, Finset.sum_filter]
    simp
  have right (s : Finset (Fin m)) : (∑ v ∈ s, F (s.erase v) v) =
      ∑ v : Fin m, if v ∈ s then F (s.erase v) v else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [left, right]
  calc
    _ = ∑ v : Fin m, ∑ t : Finset (Fin m), if v ∈ t then 0 else F t v := Finset.sum_comm
    _ = ∑ v : Fin m, ∑ s : Finset (Fin m), if v ∈ s then F (s.erase v) v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      calc
        _ = ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin m) => v ∉ t), F t v := by
          rw [Finset.sum_filter]; simp
        _ = ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin m) => v ∈ s), F (s.erase v) v := by
          refine Finset.sum_bij' (fun t _ => insert v t) (fun s _ => s.erase v) ?_ ?_ ?_ ?_ ?_
          · simp
          · simp
          · intro t ht; exact Finset.erase_insert (Finset.mem_filter.mp ht).2
          · intro s hs; exact Finset.insert_erase (Finset.mem_filter.mp hs).2
          · intro t ht; rw [Finset.erase_insert (Finset.mem_filter.mp ht).2]
        _ = _ := Finset.sum_filter _ _
    _ = _ := Finset.sum_comm

/-- Evaluate an integral boundary against a binary cochain by summing over the facets. -/
theorem pair_boundary {m : ℕ} (w : Finset (Fin m) → ZMod 2) (c : Finset (Fin m) → ℤ) :
    (∑ t : Finset (Fin m), w t * (bd c t : ZMod 2)) =
    ∑ s : Finset (Fin m), (∑ v ∈ s, w (s.erase v)) * (c s : ZMod 2) := by
  classical
  have hsgn (t : Finset (Fin m)) (v : Fin m) : (sgn t v : ZMod 2) = 1 := by
    simp [sgn, show (-1 : ZMod 2) = 1 by decide]
  simp only [bd, Int.cast_sum, Int.cast_mul, hsgn, one_mul, Finset.mul_sum, Finset.sum_mul]
  rw [sum_face_pairs (fun t v => w t * (c (insert v t) : ZMod 2))]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.insert_erase hv]

/-- The n-facets of an (n+1)-vertex coface are precisely the single-vertex deletions. -/
theorem missing_facet_count {m n : ℕ} (X : Finset (Finset (Fin m)))
    (T : Finset (Fin m)) (hT : T.card = n+1) :
    ((missing X n).filter (· ⊆ T)).card = (T.filter (fun v => T.erase v ∉ X)).card := by
  classical
  symm
  refine Finset.card_bij (fun v _ => T.erase v) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hvT, hx⟩ := Finset.mem_filter.mp hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hx⟩, Finset.erase_subset _ _⟩
    rw [Finset.card_erase_of_mem hvT, hT]; omega
  · intro v hv w hw heq
    by_contra h
    have hmem : v ∈ T.erase w := Finset.mem_erase.mpr ⟨h, (Finset.mem_filter.mp hv).1⟩
    exact Finset.notMem_erase v T (heq ▸ hmem)
  · intro s hs
    obtain ⟨hmiss, hsub⟩ := Finset.mem_filter.mp hs
    obtain ⟨_, hc, hx⟩ := Finset.mem_filter.mp hmiss
    have hnot : ¬ T ⊆ s := fun h => by have hh := Finset.card_le_card h; omega
    obtain ⟨v, hvT, hvs⟩ := Finset.not_subset.mp hnot
    have heq : T.erase v = s := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hxs
        exact Finset.mem_erase.mpr ⟨fun h => hvs (h ▸ hxs), hsub hxs⟩
      · rw [Finset.card_erase_of_mem hvT]; omega
    exact ⟨v, Finset.mem_filter.mpr ⟨hvT, heq ▸ hx⟩, heq⟩

/-- A cone on the indicator of missing ridges gives a binary cochain one degree lower. -/
noncomputable def coneWeight {m : ℕ} (X : Finset (Finset (Fin m))) (a : Fin m)
    (t : Finset (Fin m)) : ZMod 2 :=
  if a ∉ t ∧ insert a t ∉ X then 1 else 0

/-- If every coface has an even number of missing ridges, the coboundary of the cone
is the indicator of missing ridges. -/
theorem cone_coboundary {m n : ℕ} {X : Finset (Finset (Fin m))} (a : Fin m)
    (hall : ∀ T : Finset (Fin m), T.card = n+1 → Even (((missing X n).filter (· ⊆ T)).card))
    {s : Finset (Fin m)} (hs : s.card = n) :
    (∑ v ∈ s, coneWeight X a (s.erase v)) = if s ∉ X then (1 : ZMod 2) else 0 := by
  classical
  by_cases ha : a ∈ s
  · rw [Finset.sum_eq_single a]
    · simp [coneWeight, Finset.insert_erase ha]
    · intro v hv hva
      have ham : a ∈ s.erase v := Finset.mem_erase.mpr ⟨hva.symm, ha⟩
      simp [coneWeight, ham]
    · exact fun h => (h ha).elim
  · let T := insert a s
    have hT : T.card = n+1 := by rw [Finset.card_insert_of_notMem ha, hs]
    have hzero := (hall T hT).natCast_zmod_two
    rw [missing_facet_count X T hT] at hzero
    have hsum : (∑ v ∈ T, if T.erase v ∉ X then (1 : ZMod 2) else 0) = 0 := by
      rw [← Finset.sum_filter]
      simpa using hzero
    have hrow (v : Fin m) (hv : v ∈ s) :
        (if T.erase v ∉ X then (1 : ZMod 2) else 0) = coneWeight X a (s.erase v) := by
      have hav : a ≠ v := fun h => ha (h ▸ hv)
      have hnot : a ∉ s.erase v := fun h => ha (Finset.mem_of_mem_erase h)
      simp [T, Finset.erase_insert_of_ne hav, coneWeight, hnot]
    change (∑ v ∈ insert a s, if T.erase v ∉ X then (1 : ZMod 2) else 0) = 0 at hsum
    rw [Finset.sum_insert ha, Finset.sum_congr rfl hrow] at hsum
    have herase : T.erase a = s := Finset.erase_insert ha
    rw [herase] at hsum
    by_cases sx : s ∈ X
    · simpa [sx] using hsum
    · rw [if_pos sx] at hsum ⊢
      exact (show ∀ z : ZMod 2, 1 + z = 0 → z = 1 by decide) _ hsum

/-- The cone functional on a homogeneous boundary reads the coefficients of the missing faces. -/
theorem evaluate_missing {m n : ℕ} {X : Finset (Finset (Fin m))} (a : Fin m)
    (hall : ∀ T : Finset (Fin m), T.card = n+1 → Even (((missing X n).filter (· ⊆ T)).card))
    (c : Finset (Fin m) → ℤ) (hc : ∀ s, c s ≠ 0 → s.card = n) :
    (∑ t : Finset (Fin m), coneWeight X a t * (bd c t : ZMod 2)) =
      ∑ s : Finset (Fin m), if s ∉ X then (c s : ZMod 2) else 0 := by
  classical
  rw [pair_boundary]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hcs : c s = 0
  · simp [hcs]
  rw [cone_coboundary a hall (hc s hcs)]
  by_cases hs : s ∈ X <;> simp [hs]

/-- A missing n-vertex face witnesses a nonzero binary cocycle if all cofaces see
an even number of missing faces. Its signed integral boundary can be filled in X,
which rules out that cocycle when all (n−1)-vertex faces are present. -/
theorem exists_odd_missing_coface {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hn : 2 ≤ n) (ha : Acyclic X)
    (hlower : ∀ s : Finset (Fin m), s.card = n-1 → s ∈ X)
    {e : Finset (Fin m)} (he : e.card = n) (hmiss : e ∉ X) :
    ∃ T : Finset (Fin m), T.card = n+1 ∧ Odd (((missing X n).filter (· ⊆ T)).card) := by
  classical
  by_contra hno
  have hall (T : Finset (Fin m)) (hc : T.card = n+1) : Even (((missing X n).filter (· ⊆ T)).card) :=
    Nat.not_odd_iff_even.mp (fun ho => hno ⟨T, hc, ho⟩)
  let b : Finset (Fin m) → ℤ := fun s => if e = s then 1 else 0
  have hchain : IsChain X (n-2) (bd b) := by
    intro t ht
    have hcard := (bd_unit_support ht).2
    exact ⟨hlower t (by omega), by omega⟩
  obtain ⟨d, hd, hdb⟩ := ha (n-2) (bd b) hchain (bd_bd b)
  obtain ⟨a, _⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
  have hdc (s : Finset (Fin m)) (hds : d s ≠ 0) : s.card = n := by
    have hc := (hd s hds).2
    omega
  have hbc (s : Finset (Fin m)) (hbs : b s ≠ 0) : s.card = n := by
    by_contra hne
    have hes : e ≠ s := fun h => hne (h ▸ he)
    exact hbs (by simp [b, hes])
  have hsame : (∑ t : Finset (Fin m), coneWeight X a t * (bd d t : ZMod 2)) =
      ∑ t : Finset (Fin m), coneWeight X a t * (bd b t : ZMod 2) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [hdb]
  rw [evaluate_missing a hall d hdc, evaluate_missing a hall b hbc] at hsame
  have hleft : (∑ s : Finset (Fin m), if s ∉ X then (d s : ZMod 2) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    by_cases sx : s ∈ X
    · simp [sx]
    · have hzero : d s = 0 := by by_contra h; exact sx (hd s h).1
      simp [hzero]
  have hright : (∑ s : Finset (Fin m), if s ∉ X then (b s : ZMod 2) else 0) = 1 := by
    rw [Finset.sum_eq_single e]
    · simp [b, hmiss]
    · intro t _ hte
      simp [b, hte.symm]
    · simp
  rw [hleft, hright] at hsame
  exact zero_ne_one hsame

end W01MO364725.DenseParity
