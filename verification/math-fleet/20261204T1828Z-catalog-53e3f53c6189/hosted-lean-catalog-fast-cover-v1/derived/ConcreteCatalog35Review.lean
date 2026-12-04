import RegionEncoding35Review

/-!
Concrete C3333 region catalogs, with whole footprints and official Slot shapes.

The list order is the saved generator's order: lexicographic slots, retaining
shared cross tiles first, then internal tiles. The offline correspondence audit
checks this order and every numeric core clause against the exact saved CNF.
That audit is not a Lean certificate and is not used as a proof axiom here.

The structural proofs below discharge the catalog-completeness and shape-
injectivity premises of RegionEncodingReview for this concrete catalog. Numeric
ID lemmas cover the saved private tile and hole arithmetic. Exact saved-file
identity, shared-ID rank arithmetic and total numeric relabeling remain separate.

This file is uncompiled. No Lean kernel or official-target acceptance is claimed.
-/

open OMA.S_oeis_a214294 Std.Sat

namespace Packing35.ConcreteCatalogReview

def allSlots : List Slot :=
  (List.finRange 33).flatMap fun r =>
    (List.finRange 33).flatMap fun c =>
      (List.finRange 2).flatMap fun a =>
        (List.finRange 2).map fun b => (r, c, a, b)

def cross : Tile :=
  (board 35).filter (fun p => p.1 = 17 ∨ p.2 = 17)

/-- Quadrant order agrees with the saved generator: NW, NE, SW, SE. -/
def quadrant (q : Fin 4) : Tile :=
  (board 35).filter (fun p =>
    (if q.val < 2 then p.1 < 17 else 18 ≤ p.1) ∧
    (if q.val % 2 = 0 then p.2 < 17 else 18 ≤ p.2))

def interfaceCatalog : List Slot :=
  allSlots.filter (fun t => decide ((slotShape t ∩ cross).Nonempty))

/-- Shared tiles meeting the quadrant, followed by all internal tiles. -/
def quadrantCatalog (q : Fin 4) : List Slot :=
  (interfaceCatalog.filter (fun t => decide ((slotShape t ∩ quadrant q).Nonempty))) ++
    (allSlots.filter (fun t => decide (slotShape t ⊆ quadrant q)))

theorem mem_allSlots (t : Slot) : t ∈ allSlots := by
  rcases t with ⟨r, c, a, b⟩
  simp only [allSlots, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨r, c, a, b, rfl⟩

theorem quadrant_inside (q : Fin 4) : quadrant q ⊆ board 35 := by
  exact Finset.filter_subset _ _

theorem slot_inside (t : Slot) : slotShape t ⊆ board 35 := by
  rintro ⟨r, c⟩ hp
  have bounds := (mem_shape (i := t.1.val) (j := t.2.1.val)
    (a := t.2.2.1.val) (b := t.2.2.2.val)
    (r := r) (c := c) (by omega) (by omega)).mp hp
  apply mem_board.mpr
  dsimp
  omega

/-- Avoiding the cross forces both three-cell coordinate spans to avoid 17. -/
theorem no_cross_spans (t : Slot)
    (avoid : ¬ (slotShape t ∩ cross).Nonempty) :
    ¬ (t.1.val ≤ 17 ∧ 17 < t.1.val + 3) ∧
      ¬ (t.2.1.val ≤ 17 ∧ 17 < t.2.1.val + 3) := by
  constructor
  · intro span
    let p : Cell := (17, t.2.1.val + 2 * t.2.2.2.val)
    have selected : p ∈ slotShape t := by
      apply (mem_shape (i := t.1.val) (j := t.2.1.val)
        (a := t.2.2.1.val) (b := t.2.2.2.val)
        (by omega) (by omega)).mpr
      exact ⟨span.1, span.2, by omega, by omega, Or.inr rfl⟩
    apply avoid
    refine ⟨p, Finset.mem_inter.mpr ⟨selected, ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨slot_inside t selected, Or.inl rfl⟩
  · intro span
    let p : Cell := (t.1.val + 2 * t.2.2.1.val, 17)
    have selected : p ∈ slotShape t := by
      apply (mem_shape (i := t.1.val) (j := t.2.1.val)
        (a := t.2.2.1.val) (b := t.2.2.2.val)
        (by omega) (by omega)).mpr
      exact ⟨by omega, by omega, span.1, span.2, Or.inl rfl⟩
    apply avoid
    refine ⟨p, Finset.mem_inter.mpr ⟨selected, ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨slot_inside t selected, Or.inr rfl⟩

/-- A whole legal tile meeting a quadrant is shared across the cross or internal. -/
theorem quadrant_meeting_split (q : Fin 4) (t : Slot)
    (meeting : (slotShape t ∩ quadrant q).Nonempty) :
    (slotShape t ∩ cross).Nonempty ∨ slotShape t ⊆ quadrant q := by
  by_cases hit : (slotShape t ∩ cross).Nonempty
  · exact Or.inl hit
  right
  obtain ⟨⟨r, c⟩, witness⟩ := meeting
  have in_tile := (Finset.mem_inter.mp witness).1
  have in_quad := (Finset.mem_inter.mp witness).2
  have source_bounds := (mem_shape (i := t.1.val) (j := t.2.1.val)
    (a := t.2.2.1.val) (b := t.2.2.2.val)
    (r := r) (c := c) (by omega) (by omega)).mp in_tile
  have source_side :
      (if q.val < 2 then r < 17 else 18 ≤ r) ∧
      (if q.val % 2 = 0 then c < 17 else 18 ≤ c) :=
    (Finset.mem_filter.mp in_quad).2
  have spans := no_cross_spans t hit
  rintro ⟨u, v⟩ selected
  have target_bounds := (mem_shape (i := t.1.val) (j := t.2.1.val)
    (a := t.2.2.1.val) (b := t.2.2.2.val)
    (r := u) (c := v) (by omega) (by omega)).mp selected
  refine Finset.mem_filter.mpr ⟨slot_inside t selected, ?_⟩
  by_cases row_side : q.val < 2 <;> by_cases col_side : q.val % 2 = 0 <;>
    simp [row_side, col_side] at source_side ⊢ <;> omega

/-- Completeness of the actual shared-plus-internal catalog is structural. -/
theorem quadrant_catalog_complete (q : Fin 4) :
    RegionEncodingReview.CatalogComplete 35 (quadrant q) (quadrantCatalog q) slotShape := by
  intro tile legal meeting
  obtain ⟨t, rfl⟩ := shape_representable legal
  rcases quadrant_meeting_split q t meeting with hit | internal
  · exact ⟨t, by simp [quadrantCatalog, interfaceCatalog, mem_allSlots, hit, meeting], rfl⟩
  · exact ⟨t, by simp [quadrantCatalog, mem_allSlots, internal], rfl⟩

theorem quadrant_catalog_injective (q : Fin 4) :
    RegionEncodingReview.CatalogInjective (quadrantCatalog q) slotShape := by
  intro s _ t _ same
  exact slot_inj same

/-- Concrete quadrant specialization removes the two abstract catalog premises. -/
theorem quadrant_formula_physical {F : Family} (hF : IsPacking 35 F)
    (q : Fin 4) (qs : List (RegionEncodingReview.Primitive Slot))
    (good : ∀ p ∈ qs,
      RegionEncodingReview.Primitive.valid (quadrantCatalog q) slotShape (quadrant q) p) :
    (RegionEncodingReview.formula (quadrantCatalog q) slotShape qs).eval
      (RegionEncodingReview.valuation 35 (quadrant q) F slotShape) = true := by
  exact RegionEncodingReview.formula_physical hF (quadrant_inside q)
    (quadrant_catalog_complete q) (quadrant_catalog_injective q) qs good

abbrev InternalSlot := Fin 15 × Fin 15 × Fin 2 × Fin 2
abbrev LocalCell := Fin 17 × Fin 17

/-- Saved inlined ID for an internal tile, in row/column/orientation order. -/
def internalCode (q : Fin 4) (t : InternalSlot) : ℕ :=
  11259 + 1846 * q.val +
    (((t.1.val * 15 + t.2.1.val) * 2 + t.2.2.1.val) * 2 + t.2.2.2.val)

/-- Saved inlined ID for a hole, in local row-major order. -/
def holeCode (q : Fin 4) (p : LocalCell) : ℕ :=
  12159 + 1846 * q.val + 17 * p.1.val + p.2.val

theorem internalCode_injective :
    Function.Injective (fun qt : Fin 4 × InternalSlot => internalCode qt.1 qt.2) := by
  rintro ⟨q, r, c, a, b⟩ ⟨q', r', c', a', b'⟩ same
  have hq : q = q' := by
    fin_cases q <;> fin_cases q' <;> first
      | rfl
      | exfalso
        simp [internalCode] at same
        omega
  have hqv : q.val = q'.val := congrArg Fin.val hq
  dsimp [internalCode] at same
  -- Keep the equal-code hypothesis and expose one arithmetic goal at a time.
  have hr : r.val = r'.val := by omega
  have hc : c.val = c'.val := by omega
  have ha : a.val = a'.val := by omega
  have hb : b.val = b'.val := by omega
  exact Prod.ext hq (Prod.ext (Fin.ext hr)
    (Prod.ext (Fin.ext hc) (Prod.ext (Fin.ext ha) (Fin.ext hb))))

theorem holeCode_injective :
    Function.Injective (fun qp : Fin 4 × LocalCell => holeCode qp.1 qp.2) := by
  rintro ⟨q, r, c⟩ ⟨q', r', c'⟩ same
  have hq : q = q' := by
    fin_cases q <;> fin_cases q' <;> first
      | rfl
      | exfalso
        simp [holeCode] at same
        omega
  have hqv : q.val = q'.val := congrArg Fin.val hq
  dsimp [holeCode] at same
  have hr : r.val = r'.val := by omega
  have hc : c.val = c'.val := by omega
  exact Prod.ext hq (Prod.ext (Fin.ext hr) (Fin.ext hc))

theorem internalCode_ne_holeCode (q q' : Fin 4) (t : InternalSlot) (p : LocalCell) :
    internalCode q t ≠ holeCode q' p := by
  rcases t with ⟨r, c, a, b⟩
  rcases p with ⟨r', c'⟩
  intro same
  fin_cases q <;> fin_cases q' <;>
    simp [internalCode, holeCode] at same <;> omega

#print axioms mem_allSlots
#print axioms quadrant_inside
#print axioms slot_inside
#print axioms no_cross_spans
#print axioms quadrant_meeting_split
#print axioms quadrant_catalog_complete
#print axioms quadrant_catalog_injective
#print axioms quadrant_formula_physical
#print axioms internalCode_injective
#print axioms holeCode_injective
#print axioms internalCode_ne_holeCode

end Packing35.ConcreteCatalogReview
