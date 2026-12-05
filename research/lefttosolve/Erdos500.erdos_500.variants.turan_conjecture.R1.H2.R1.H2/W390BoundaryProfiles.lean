import W390BoundaryRows

/-! The finite light rows with cost strictly less than the candidate minimum. -/
namespace W390WeightedBoundary

open W390AnchoredWitness

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev AllowedCount (n : ℕ) := n ≠ 1 ∧ n ≠ 4

/-- For a fixed light vertex, its ten four-sets obtained using three heavy vertices. -/
abbrev RowLegal (m : Fin 1024) :=
  AllowedCount (bit m.val 0 + bit m.val 1 + bit m.val 4 + 0) ∧
  AllowedCount (bit m.val 0 + bit m.val 2 + bit m.val 5 + 0) ∧
  AllowedCount (bit m.val 0 + bit m.val 3 + bit m.val 6 + 0) ∧
  AllowedCount (bit m.val 1 + bit m.val 2 + bit m.val 7 + 0) ∧
  AllowedCount (bit m.val 1 + bit m.val 3 + bit m.val 8 + 1) ∧
  AllowedCount (bit m.val 2 + bit m.val 3 + bit m.val 9 + 1) ∧
  AllowedCount (bit m.val 4 + bit m.val 5 + bit m.val 7 + 0) ∧
  AllowedCount (bit m.val 4 + bit m.val 6 + bit m.val 8 + 1) ∧
  AllowedCount (bit m.val 5 + bit m.val 6 + bit m.val 9 + 1) ∧
  AllowedCount (bit m.val 7 + bit m.val 8 + bit m.val 9 + 0)

theorem clean_row (H : Graph) (law : W390LinkVC.CleanLaw (W390FaceLaw.bit H))
    (fixed : HeavyFixed H) (a : Fin 4) : RowLegal (rowMask (W390FaceLaw.bit H) a) := by
  let e := W390FaceLaw.bit H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : (e 4 5 6 : ℕ) = 0 :=
      (heavy_bit H fixed 4 5 6 (by decide) (by decide)).trans (by decide +kernel)
    have k := law (light a) 4 5 6
    change AllowedCount ((e (light a) 4 5 : ℕ) + (e (light a) 4 6 : ℕ) + (e (light a) 5 6 : ℕ) + (e 4 5 6 : ℕ)) at k
    rw [h] at k
    rw [row_bit (W390FaceLaw.bit H) a (0 : Fin 10), row_bit (W390FaceLaw.bit H) a (1 : Fin 10), row_bit (W390FaceLaw.bit H) a (4 : Fin 10)]
    exact k
  · have h : (e 4 5 7 : ℕ) = 0 :=
      (heavy_bit H fixed 4 5 7 (by decide) (by decide)).trans (by decide +kernel)
    have k := law (light a) 4 5 7
    change AllowedCount ((e (light a) 4 5 : ℕ) + (e (light a) 4 7 : ℕ) + (e (light a) 5 7 : ℕ) + (e 4 5 7 : ℕ)) at k
    rw [h] at k
    rw [row_bit (W390FaceLaw.bit H) a (0 : Fin 10), row_bit (W390FaceLaw.bit H) a (2 : Fin 10), row_bit (W390FaceLaw.bit H) a (5 : Fin 10)]
    exact k
  · have h : (e 4 5 8 : ℕ) = 0 :=
      (heavy_bit H fixed 4 5 8 (by decide) (by decide)).trans (by decide +kernel)
    have k := law (light a) 4 5 8
    change AllowedCount ((e (light a) 4 5 : ℕ) + (e (light a) 4 8 : ℕ) + (e (light a) 5 8 : ℕ) + (e 4 5 8 : ℕ)) at k
    rw [h] at k
    rw [row_bit (W390FaceLaw.bit H) a (0 : Fin 10), row_bit (W390FaceLaw.bit H) a (3 : Fin 10), row_bit (W390FaceLaw.bit H) a (6 : Fin 10)]
    exact k
  · have h : (e 4 6 7 : ℕ) = 0 :=
      (heavy_bit H fixed 4 6 7 (by decide) (by decide)).trans (by decide +kernel)
    have k := law (light a) 4 6 7
    change AllowedCount ((e (light a) 4 6 : ℕ) + (e (light a) 4 7 : ℕ) + (e (light a) 6 7 : ℕ) + (e 4 6 7 : ℕ)) at k
    rw [h] at k
    rw [row_bit (W390FaceLaw.bit H) a (1 : Fin 10), row_bit (W390FaceLaw.bit H) a (2 : Fin 10), row_bit (W390FaceLaw.bit H) a (7 : Fin 10)]
    exact k
  · have h : (e 4 6 8 : ℕ) = 1 :=
      (heavy_bit H fixed 4 6 8 (by decide) (by decide)).trans (by decide +kernel)
    have k := law (light a) 4 6 8
    change AllowedCount ((e (light a) 4 6 : ℕ) + (e (light a) 4 8 : ℕ) + (e (light a) 6 8 : ℕ) + (e 4 6 8 : ℕ)) at k
    rw [h] at k
    rw [row_bit (W390FaceLaw.bit H) a (1 : Fin 10), row_bit (W390FaceLaw.bit H) a (3 : Fin 10), row_bit (W390FaceLaw.bit H) a (8 : Fin 10)]
    exact k
  · have h : (e 4 7 8 : ℕ) = 1 :=
      (heavy_bit H fixed 4 7 8 (by decide) (by decide)).trans (by decide +kernel)
    have k := law (light a) 4 7 8
    change AllowedCount ((e (light a) 4 7 : ℕ) + (e (light a) 4 8 : ℕ) + (e (light a) 7 8 : ℕ) + (e 4 7 8 : ℕ)) at k
    rw [h] at k
    rw [row_bit (W390FaceLaw.bit H) a (2 : Fin 10), row_bit (W390FaceLaw.bit H) a (3 : Fin 10), row_bit (W390FaceLaw.bit H) a (9 : Fin 10)]
    exact k
  · have h : (e 5 6 7 : ℕ) = 0 :=
      (heavy_bit H fixed 5 6 7 (by decide) (by decide)).trans (by decide +kernel)
    have k := law (light a) 5 6 7
    change AllowedCount ((e (light a) 5 6 : ℕ) + (e (light a) 5 7 : ℕ) + (e (light a) 6 7 : ℕ) + (e 5 6 7 : ℕ)) at k
    rw [h] at k
    rw [row_bit (W390FaceLaw.bit H) a (4 : Fin 10), row_bit (W390FaceLaw.bit H) a (5 : Fin 10), row_bit (W390FaceLaw.bit H) a (7 : Fin 10)]
    exact k
  · have h : (e 5 6 8 : ℕ) = 1 :=
      (heavy_bit H fixed 5 6 8 (by decide) (by decide)).trans (by decide +kernel)
    have k := law (light a) 5 6 8
    change AllowedCount ((e (light a) 5 6 : ℕ) + (e (light a) 5 8 : ℕ) + (e (light a) 6 8 : ℕ) + (e 5 6 8 : ℕ)) at k
    rw [h] at k
    rw [row_bit (W390FaceLaw.bit H) a (4 : Fin 10), row_bit (W390FaceLaw.bit H) a (6 : Fin 10), row_bit (W390FaceLaw.bit H) a (8 : Fin 10)]
    exact k
  · have h : (e 5 7 8 : ℕ) = 1 :=
      (heavy_bit H fixed 5 7 8 (by decide) (by decide)).trans (by decide +kernel)
    have k := law (light a) 5 7 8
    change AllowedCount ((e (light a) 5 7 : ℕ) + (e (light a) 5 8 : ℕ) + (e (light a) 7 8 : ℕ) + (e 5 7 8 : ℕ)) at k
    rw [h] at k
    rw [row_bit (W390FaceLaw.bit H) a (5 : Fin 10), row_bit (W390FaceLaw.bit H) a (6 : Fin 10), row_bit (W390FaceLaw.bit H) a (9 : Fin 10)]
    exact k
  · have h : (e 6 7 8 : ℕ) = 0 :=
      (heavy_bit H fixed 6 7 8 (by decide) (by decide)).trans (by decide +kernel)
    have k := law (light a) 6 7 8
    change AllowedCount ((e (light a) 6 7 : ℕ) + (e (light a) 6 8 : ℕ) + (e (light a) 7 8 : ℕ) + (e 6 7 8 : ℕ)) at k
    rw [h] at k
    rw [row_bit (W390FaceLaw.bit H) a (7 : Fin 10), row_bit (W390FaceLaw.bit H) a (8 : Fin 10), row_bit (W390FaceLaw.bit H) a (9 : Fin 10)]
    exact k

abbrev Allowed0 (m : Fin 1024) := m = 420 ∨ m = 492 ∨ m = 840 ∨ m = 932
theorem row_options_0 : ∀ m : Fin 1024, RowLegal m → rowCost 0 m < 122974560 → Allowed0 m := by
  decide +kernel

abbrev Allowed1 (m : Fin 1024) := m = 658 ∨ m = 694
theorem row_options_1 : ∀ m : Fin 1024, RowLegal m → rowCost 1 m < 122974560 → Allowed1 m := by
  decide +kernel

abbrev Allowed2 (m : Fin 1024) := m = 438 ∨ m = 822 ∨ m = 914 ∨ m = 950
theorem row_options_2 : ∀ m : Fin 1024, RowLegal m → rowCost 2 m < 122974560 → Allowed2 m := by
  decide +kernel

abbrev Allowed3 (m : Fin 1024) := m = 57 ∨ m = 121 ∨ m = 127
theorem row_options_3 : ∀ m : Fin 1024, RowLegal m → rowCost 3 m < 122974560 → Allowed3 m := by
  decide +kernel

/-- The twelve and only subthreshold combinations of the four affordable clean rows. -/
abbrev ShortProfile (a b c d : Fin 1024) :=
  (a = 420 ∧ b = 658 ∧ c = 914 ∧ d = 121) ∨
  (a = 492 ∧ b = 658 ∧ c = 438 ∧ d = 121) ∨
  (a = 492 ∧ b = 658 ∧ c = 822 ∧ d = 121) ∨
  (a = 492 ∧ b = 658 ∧ c = 914 ∧ d = 57) ∨
  (a = 492 ∧ b = 658 ∧ c = 914 ∧ d = 121) ∨
  (a = 492 ∧ b = 658 ∧ c = 914 ∧ d = 127) ∨
  (a = 492 ∧ b = 658 ∧ c = 950 ∧ d = 57) ∨
  (a = 492 ∧ b = 658 ∧ c = 950 ∧ d = 121) ∨
  (a = 492 ∧ b = 694 ∧ c = 914 ∧ d = 57) ∨
  (a = 492 ∧ b = 694 ∧ c = 914 ∧ d = 121) ∨
  (a = 840 ∧ b = 658 ∧ c = 914 ∧ d = 121) ∨
  (a = 932 ∧ b = 658 ∧ c = 914 ∧ d = 121)

theorem short_profile {a b c d : Fin 1024} (ha : Allowed0 a) (hb : Allowed1 b)
    (hc : Allowed2 c) (hd : Allowed3 d)
    (cheap : rowCost 0 a + rowCost 1 b + rowCost 2 c + rowCost 3 d < 122974560) : ShortProfile a b c d := by
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl
  all_goals revert cheap
  all_goals decide +kernel

end W390WeightedBoundary
