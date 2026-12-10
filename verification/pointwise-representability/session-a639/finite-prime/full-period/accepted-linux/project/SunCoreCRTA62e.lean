import Mathlib

/-!
# Chinese remainder realization for the five core axes of OEIS A308734

The core-axis decomposition and its original mathematical attribution remain
with session 91c7b2. Session sess-20261210-0100-a62e contributes this separate
CRT bridge. The proof combines congruences using coprimality and compares
finite cardinalities, without enumerating the 2027025 representatives.
-/

namespace SunCoreCRTA62e

/-- The five core coordinates, ordered as 81, 25, 7, 11, 13. -/
abbrev AxisTuple := Fin 81 × Fin 25 × Fin 7 × Fin 11 × Fin 13

/-- The genuine core residues of a representative. -/
def residues (r : Fin 2027025) : AxisTuple :=
  (⟨r.val % 81, Nat.mod_lt _ (by decide)⟩,
   ⟨r.val % 25, Nat.mod_lt _ (by decide)⟩,
   ⟨r.val % 7, Nat.mod_lt _ (by decide)⟩,
   ⟨r.val % 11, Nat.mod_lt _ (by decide)⟩,
   ⟨r.val % 13, Nat.mod_lt _ (by decide)⟩)

/-- All five congruences determine the bounded representative uniquely. -/
theorem residues_injective : Function.Injective residues := by
  intro x y h
  have h81 : x.val ≡ y.val [MOD 81] :=
    congrArg (fun a : AxisTuple => a.1.val) h
  have h25 : x.val ≡ y.val [MOD 25] :=
    congrArg (fun a : AxisTuple => a.2.1.val) h
  have h7 : x.val ≡ y.val [MOD 7] :=
    congrArg (fun a : AxisTuple => a.2.2.1.val) h
  have h11 : x.val ≡ y.val [MOD 11] :=
    congrArg (fun a : AxisTuple => a.2.2.2.1.val) h
  have h13 : x.val ≡ y.val [MOD 13] :=
    congrArg (fun a : AxisTuple => a.2.2.2.2.val) h
  have h2025 : x.val ≡ y.val [MOD 2025] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (show Nat.Coprime 81 25 by decide)).mp
      ⟨h81, h25⟩
  have h14175 : x.val ≡ y.val [MOD 14175] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (show Nat.Coprime 2025 7 by decide)).mp
      ⟨h2025, h7⟩
  have h155925 : x.val ≡ y.val [MOD 155925] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (show Nat.Coprime 14175 11 by decide)).mp
      ⟨h14175, h11⟩
  have h2027025 : x.val ≡ y.val [MOD 2027025] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (show Nat.Coprime 155925 13 by decide)).mp
      ⟨h155925, h13⟩
  apply Fin.ext
  change x.val % 2027025 = y.val % 2027025 at h2027025
  simpa only [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using h2027025

/-- Every possible tuple of residues is realized by a representative. -/
theorem residues_surjective : Function.Surjective residues := by
  have himage : Finset.univ.image residues = (Finset.univ : Finset AxisTuple) := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ residues_injective]
    norm_num [AxisTuple]
  intro a
  have ha : a ∈ Finset.univ.image residues := himage.symm ▸ Finset.mem_univ a
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp ha
  exact ⟨r, hr⟩

/-- Exact CRT equivalence for the complete core period. -/
noncomputable def crtEquiv : Fin 2027025 ≃ AxisTuple :=
  Equiv.ofBijective residues ⟨residues_injective, residues_surjective⟩

@[simp]
theorem crtEquiv_apply (r : Fin 2027025) : crtEquiv r = residues r := rfl

/-- The bounded representative realizing a prescribed tuple. -/
noncomputable def realize (a : AxisTuple) : Fin 2027025 := crtEquiv.symm a

@[simp]
theorem residues_realize (a : AxisTuple) : residues (realize a) = a :=
  crtEquiv.apply_symm_apply a

@[simp]
theorem realize_residues (r : Fin 2027025) : realize (residues r) = r :=
  crtEquiv.symm_apply_apply r

theorem realize_injective : Function.Injective realize := crtEquiv.symm.injective

/-- The CRT map is characterized by five elementary remainder equations. -/
theorem crtEquiv_eq_iff (r : Fin 2027025) (a : AxisTuple) :
    crtEquiv r = a ↔
      r.val % 81 = a.1.val ∧
      r.val % 25 = a.2.1.val ∧
      r.val % 7 = a.2.2.1.val ∧
      r.val % 11 = a.2.2.2.1.val ∧
      r.val % 13 = a.2.2.2.2.val := by
  simp only [crtEquiv_apply, residues, Prod.ext_iff, Fin.ext_iff]

/-- Remainder equations for a realized tuple. -/
theorem realize_mods (a : AxisTuple) :
    (realize a).val % 81 = a.1.val ∧
    (realize a).val % 25 = a.2.1.val ∧
    (realize a).val % 7 = a.2.2.1.val ∧
    (realize a).val % 11 = a.2.2.2.1.val ∧
    (realize a).val % 13 = a.2.2.2.2.val :=
  (crtEquiv_eq_iff (realize a) a).mp (crtEquiv.apply_symm_apply a)

/-- CRT existence and uniqueness using only natural remainder equations. -/
theorem exists_unique_representative (a : AxisTuple) :
    ∃! r : Fin 2027025,
      r.val % 81 = a.1.val ∧
      r.val % 25 = a.2.1.val ∧
      r.val % 7 = a.2.2.1.val ∧
      r.val % 11 = a.2.2.2.1.val ∧
      r.val % 13 = a.2.2.2.2.val := by
  refine ⟨realize a, realize_mods a, ?_⟩
  intro r hr
  apply crtEquiv.injective
  exact ((crtEquiv_eq_iff r a).mpr hr).trans (crtEquiv.apply_symm_apply a).symm

/-- Cartesian product of arbitrary axis survivor finsets. -/
def survivingTuples (s81 : Finset (Fin 81)) (s25 : Finset (Fin 25))
    (s7 : Finset (Fin 7)) (s11 : Finset (Fin 11)) (s13 : Finset (Fin 13)) :
    Finset AxisTuple :=
  s81.product (s25.product (s7.product (s11.product s13)))

/-- Realization of all independent surviving axis choices. -/
noncomputable def survivingRepresentatives
    (s81 : Finset (Fin 81)) (s25 : Finset (Fin 25))
    (s7 : Finset (Fin 7)) (s11 : Finset (Fin 11)) (s13 : Finset (Fin 13)) :
    Finset (Fin 2027025) :=
  (survivingTuples s81 s25 s7 s11 s13).image realize

/-- A representative survives exactly when all its genuine residues survive. -/
theorem mem_survivingRepresentatives
    (s81 : Finset (Fin 81)) (s25 : Finset (Fin 25))
    (s7 : Finset (Fin 7)) (s11 : Finset (Fin 11)) (s13 : Finset (Fin 13))
    (r : Fin 2027025) :
    r ∈ survivingRepresentatives s81 s25 s7 s11 s13 ↔
      (residues r).1 ∈ s81 ∧
      (residues r).2.1 ∈ s25 ∧
      (residues r).2.2.1 ∈ s7 ∧
      (residues r).2.2.2.1 ∈ s11 ∧
      (residues r).2.2.2.2 ∈ s13 := by
  rw [survivingRepresentatives, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa only [residues_realize, survivingTuples, Finset.product_eq_sprod,
      Finset.mem_product] using ha
  · intro h
    refine ⟨residues r, ?_, realize_residues r⟩
    simpa only [survivingTuples, Finset.product_eq_sprod, Finset.mem_product] using h

/-- The image construction equals the direct residue filter. -/
theorem survivingRepresentatives_eq_filter
    (s81 : Finset (Fin 81)) (s25 : Finset (Fin 25))
    (s7 : Finset (Fin 7)) (s11 : Finset (Fin 11)) (s13 : Finset (Fin 13)) :
    survivingRepresentatives s81 s25 s7 s11 s13 =
      Finset.univ.filter (fun r : Fin 2027025 =>
        (residues r).1 ∈ s81 ∧
        (residues r).2.1 ∈ s25 ∧
        (residues r).2.2.1 ∈ s7 ∧
        (residues r).2.2.2.1 ∈ s11 ∧
        (residues r).2.2.2.2 ∈ s13) := by
  ext r
  simp only [mem_survivingRepresentatives, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Exact survivor count, with no enumeration of the complete core period. -/
theorem card_survivingRepresentatives
    (s81 : Finset (Fin 81)) (s25 : Finset (Fin 25))
    (s7 : Finset (Fin 7)) (s11 : Finset (Fin 11)) (s13 : Finset (Fin 13)) :
    (survivingRepresentatives s81 s25 s7 s11 s13).card =
      s81.card * s25.card * s7.card * s11.card * s13.card := by
  rw [survivingRepresentatives, Finset.card_image_of_injective _ realize_injective]
  simp only [survivingTuples, Finset.product_eq_sprod, Finset.card_product,
    Nat.mul_assoc]

/-- Exact counting bridge for directly filtered representatives. -/
theorem card_filter_residues
    (s81 : Finset (Fin 81)) (s25 : Finset (Fin 25))
    (s7 : Finset (Fin 7)) (s11 : Finset (Fin 11)) (s13 : Finset (Fin 13)) :
    (Finset.univ.filter (fun r : Fin 2027025 =>
      (residues r).1 ∈ s81 ∧
      (residues r).2.1 ∈ s25 ∧
      (residues r).2.2.1 ∈ s7 ∧
      (residues r).2.2.2.1 ∈ s11 ∧
      (residues r).2.2.2.2 ∈ s13)).card =
      s81.card * s25.card * s7.card * s11.card * s13.card := by
  rw [← survivingRepresentatives_eq_filter]
  exact card_survivingRepresentatives s81 s25 s7 s11 s13

end SunCoreCRTA62e
