import OriginalMixedLineInvariant

open scoped BigOperators
open Finset

namespace E138Regularity.OriginalMixedMark

/-- Count incidences using the same origin across all selected heights. -/
theorem fixed_origin_many_heights {X Z : Type*} [Fintype X] [Nonempty X]
    [DecidableEq X] (H : Finset Z) (C : Z → Finset X) (r : ℕ)
    (hr : ∀ z ∈ H, r ≤ (C z).card) :
    ∃ x : X, H.card * r ≤ Fintype.card X * (H.filter (fun z => x ∈ C z)).card := by
  classical
  let n (x : X) := (H.filter fun z => x ∈ C z).card
  obtain ⟨x, _, hmax⟩ := Finset.exists_max_image univ n Finset.univ_nonempty
  refine ⟨x, ?_⟩
  have hrow (z : Z) : (C z).card = ∑ a : X, (if a ∈ C z then 1 else 0 : ℕ) := by
    simp
  have hcol (a : X) : (∑ z ∈ H, (if a ∈ C z then 1 else 0 : ℕ)) = n a := by
    simp [n]
  calc
    H.card * r = ∑ _z ∈ H, r := by simp
    _ ≤ ∑ z ∈ H, (C z).card := Finset.sum_le_sum hr
    _ = ∑ z ∈ H, ∑ a : X, (if a ∈ C z then 1 else 0 : ℕ) := by simp_rw [hrow]
    _ = ∑ a : X, ∑ z ∈ H, (if a ∈ C z then 1 else 0 : ℕ) := Finset.sum_comm
    _ = ∑ a : X, n a := by simp_rw [hcol]
    _ ≤ ∑ _a : X, n x := Finset.sum_le_sum hmax
    _ = _ := by simp [n]

variable {I G Z V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup G] [AddCommGroup Z] [AddCommGroup V]

/-- The actual mixed difference at a fixed physical origin preserves the original
vertical Freiman law wherever all corners are genuine. -/
theorem fixed_origin_vertical_freiman (A : Set ((I → G) × Z))
    (F : (I → G) → Z → V)
    (hvertical : ∀ w, IsAddFreimanHom 2 {z | (w, z) ∈ A} Set.univ (F w))
    (x h : I → G) (H : Set Z) (tag : Z → V)
    (hA : ∀ z ∈ H, ∀ S, (corner x h S, z) ∈ A)
    (htag : ∀ z ∈ H, mixed (fun w => F w z) x h = tag z) :
    IsAddFreimanHom 2 H Set.univ tag := by
  classical
  refine isAddFreimanHom_two.mpr ⟨fun _ _ => Set.mem_univ _, ?_⟩
  intro a ha b hb c hc d hd he
  rw [← htag a ha, ← htag b hb, ← htag c hc, ← htag d hd]
  simp only [mixed, signedCornerSum, ← Finset.sum_add_distrib, ← smul_add]
  apply Finset.sum_congr rfl
  intro S _
  exact congrArg (fun v : V => (-1 : ℤ) ^ (Fintype.card I - S.card) • v)
    ((hvertical (corner x h S)).add_eq_add
      (hA a ha S) (hA b hb S) (hA c hc S) (hA d hd S) he)

/-- A shared physical basepoint transfers the vertical law to the actual modal tag.
The full popular origin fiber remains available for every retained height. -/
theorem popular_modal_vertical_fiber [Fintype G] [DecidableEq G]
    (A : Set ((I → G) × Z)) (F : (I → G) → Z → V)
    (hvertical : ∀ w, IsAddFreimanHom 2 {z | (w, z) ∈ A} Set.univ (F w))
    (h : I → G) (H : Finset Z) (C : Z → Finset (I → G))
    (tag : Z → V) (r : ℕ) (hr : ∀ z ∈ H, r ≤ (C z).card)
    (hv : ∀ z ∈ H, ∀ a ∈ C z,
      (∀ S, (corner a h S, z) ∈ A) ∧ mixed (fun w => F w z) a h = tag z) :
    ∃ (a : I → G) (B : Finset Z), B ⊆ H ∧
      H.card * r ≤ Fintype.card (I → G) * B.card ∧
      IsAddFreimanHom 2 (B : Set Z) Set.univ tag ∧
      ∀ z ∈ B, a ∈ C z ∧ r ≤ (C z).card ∧
        (∀ S, (corner a h S, z) ∈ A) ∧ mixed (fun w => F w z) a h = tag z := by
  classical
  obtain ⟨a, ha⟩ := fixed_origin_many_heights H C r hr
  let B := H.filter fun z => a ∈ C z
  have hB z (hz : z ∈ B) : z ∈ H ∧ a ∈ C z := Finset.mem_filter.mp hz
  refine ⟨a, B, Finset.filter_subset _ _, ha, ?_, ?_⟩
  · apply fixed_origin_vertical_freiman A F hvertical a h
    · intro z hz
      exact (hv z (hB z hz).1 a (hB z hz).2).1
    · intro z hz
      exact (hv z (hB z hz).1 a (hB z hz).2).2
  · intro z hz
    obtain ⟨hzH, haC⟩ := hB z hz
    exact ⟨haC, hr z hzH, hv z hzH a haC⟩

end E138Regularity.OriginalMixedMark
