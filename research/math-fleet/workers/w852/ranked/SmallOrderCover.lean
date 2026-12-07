import HomogeneousOrdinalProducts

/-! A small-order countable cover obstructs the full point partition property. -/

namespace OrdinalRay

open Ordinal Set

/-- If each member of a countable cover has order type below α, a point
coloring by ℕ has no monochromatic full copy. Overlaps are allowed. -/
theorem short_cover_obstructs_homogeneous (α : Ordinal.{0})
    (pieces : ℕ → Set α.ToType) (covers : ∀ x, ∃ n, x ∈ pieces n)
    (short : ∀ n, typeLT (pieces n) < α) :
    ¬ HomogeneousOrderCopies ℕ (fun x y : α.ToType => x < y) := by
  classical
  let color (x : α.ToType) := (covers x).choose
  have inside (x : α.ToType) : x ∈ pieces (color x) := (covers x).choose_spec
  intro homogeneous
  obtain ⟨c, e, constant⟩ := homogeneous color
  let f (x : α.ToType) : pieces c := ⟨e x, by
    have hx := inside (e x)
    rwa [constant x] at hx⟩
  let embed : (fun x y : α.ToType => x < y) ↪r (fun x y : pieces c => x < y) :=
    { toEmbedding := ⟨f, fun {_ _} h => e.injective (congrArg Subtype.val h)⟩
      map_rel_iff' := fun {_ _} => e.map_rel_iff }
  have big : typeLT α.ToType ≤ typeLT (pieces c) := Ordinal.type_le_iff'.mpr ⟨embed⟩
  exact (short c).not_ge (by simpa only [Ordinal.type_toType] using big)

/-- A countable sequence strictly cofinal in the canonical order already
prevents monochromatic full point copies. -/
theorem countable_cofinal_sequence_obstructs_points (α : Ordinal.{0})
    (bound : ℕ → α.ToType) (cofinal : ∀ x, ∃ n, x < bound n) :
    ¬ HomogeneousOrderCopies ℕ (fun x y : α.ToType => x < y) := by
  apply short_cover_obstructs_homogeneous α (fun n => Set.Iio (bound n)) cofinal
  intro n
  exact (Ordinal.type_Iio_lt (bound n)).trans_lt (Ordinal.typein_lt_self (bound n))

end OrdinalRay

#print axioms OrdinalRay.short_cover_obstructs_homogeneous

#print axioms OrdinalRay.countable_cofinal_sequence_obstructs_points
