import FiniteColorCompactness
import RowInteraction

/-! # Chromatic obstructions at principal ordinals -/

namespace OrdinalRay

open Ordinal SimpleGraph Set

/-- At a principal target, a finite coloring of a full-order carrier
has a full-order color class. -/
theorem finite_coloring_full_class {V C : Type} [LinearOrder V] [WellFoundedLT V] [Finite C]
    (η : Ordinal.{0}) (size : typeLT V = ω ^ η) (color : V → C) :
    ∃ c : C, typeLT (color ⁻¹' {c}) = ω ^ η := by
  classical
  let _ := Fintype.ofFinite C
  by_contra! misses
  have short (c : C) : typeLT (color ⁻¹' {c}) < ω ^ η :=
    lt_of_le_of_ne ((Ordinal.type_set_le _).trans_eq size) (misses c)
  have small := OMA.Erdos601EHM.omega0_opow_biUnion_finset_lt (F := Finset.univ)
    (A := fun c : C => color ⁻¹' {c}) (fun c _ => short c)
  have cover : (⋃ c ∈ (Finset.univ : Finset C), color ⁻¹' {c}) = Set.univ := by
    ext x
    simp
  rw [cover, OMA.Erdos601EHM.typeLT_univ, size] at small
  exact small.false

/-- Every finitely colorable graph of principal order type has a full
independent set, without any assumption about rays. -/
theorem principal_copy_of_finite_coloring {V : Type} [LinearOrder V] [WellFoundedLT V]
    (η : Ordinal.{0}) (size : typeLT V = ω ^ η) (G : SimpleGraph V) {n : ℕ}
    (finiteColor : G.Colorable n) : ω ^ η ∈ independentSpectrum G := by
  obtain ⟨color⟩ := finiteColor
  obtain ⟨c,full⟩ := finite_coloring_full_class η size (fun x => color x)
  exact ⟨_,color.isIndepSet_colorClass c,full⟩

/-- Absent principal independent types are detected by finite chromatic
obstructions inside every suborder of precisely that type. -/
theorem finite_obstruction_in_every_principal_suborder {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (η : Ordinal.{0}) (absent : ω ^ η ∉ independentSpectrum G)
    (S : Set V) (full : typeLT S = ω ^ η) (n : ℕ) :
    ∃ F : Finset S, ¬ ((G.induce S).induce (F : Set S)).Colorable n := by
  apply finite_chromatic_obstruction
  intro bounded
  have inside := principal_copy_of_finite_coloring η full (G.induce S) bounded
  exact absent (spectrum_comap_subset G (Subtype.val : S → V) (fun _ _ h => h) inside)

/-- The criterion is exact: every full target suborder contains finite
chromatic obstructions to every fixed palette if and only if the target
does not occur in the independent spectrum. -/
theorem principal_spectrum_absent_iff_finite_obstructions {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (η : Ordinal.{0}) :
    ω ^ η ∉ independentSpectrum G ↔ ∀ S : Set V, typeLT S = ω ^ η → ∀ n : ℕ,
      ∃ F : Finset S, ¬ ((G.induce S).induce (F : Set S)).Colorable n := by
  constructor
  · exact finite_obstruction_in_every_principal_suborder G η
  · rintro all ⟨S, free, full⟩
    obtain ⟨F, obstruction⟩ := all S full 1
    apply obstruction
    refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
    intro x y edge
    have original : G.Adj x.val.val y.val.val := edge
    exact (free x.val.property y.val.property original.ne original).elim

end OrdinalRay

#print axioms OrdinalRay.finite_coloring_full_class
#print axioms OrdinalRay.principal_copy_of_finite_coloring
#print axioms OrdinalRay.finite_obstruction_in_every_principal_suborder
#print axioms OrdinalRay.principal_spectrum_absent_iff_finite_obstructions
