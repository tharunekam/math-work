import FieldGramNormalized
import FieldGramPage08
import FieldRegisteredPage08

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5426 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5426.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5426_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5426.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5426.spectrum_checked spectrum_5426 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5426_0 Erdos132.ElevenSpectrum.Root5426.coordinates0_checked
    PrimitiveData.primitive_5426_0 Data.r5426_0_exact PrimitiveData.matches_5426_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5426_0).1
    Erdos132.FieldTables.indexing_5426_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5426

theorem physical_5427 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5427.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5427_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5427.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5427.spectrum_checked spectrum_5427 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5427_0 Erdos132.ElevenSpectrum.Root5427.coordinates0_checked
    PrimitiveData.primitive_5427_0 Data.r5427_0_exact PrimitiveData.matches_5427_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5427_0).1
    Erdos132.FieldTables.indexing_5427_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5427

theorem physical_5429 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5429.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5429_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5429.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5429.spectrum_checked spectrum_5429 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5429_0 Erdos132.ElevenSpectrum.Root5429.coordinates0_checked
    PrimitiveData.primitive_5429_0 Data.r5429_0_exact PrimitiveData.matches_5429_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5429_0).1
    Erdos132.FieldTables.indexing_5429_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5429

theorem physical_5430 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5430.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5430_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5430.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5430.spectrum_checked spectrum_5430 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5430_0 Erdos132.ElevenSpectrum.Root5430.coordinates0_checked
    PrimitiveData.primitive_5430_0 Data.r5430_0_exact PrimitiveData.matches_5430_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5430_0).1
    Erdos132.FieldTables.indexing_5430_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5430

theorem physical_5431 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5431.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5431_0 x q ∨
    NormalizedCore Erdos132.FieldSpoke.Data.r5431_1 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5431.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5431.spectrum_checked spectrum_5431 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with member|member
  · subst h
    apply Or.inl
    exact physical_branch coordinates_5431_0 Erdos132.ElevenSpectrum.Root5431.coordinates0_checked
      PrimitiveData.primitive_5431_0 Data.r5431_0_exact PrimitiveData.matches_5431_0
      (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5431_0).1
      Erdos132.FieldTables.indexing_5431_0 (by decide +kernel) x q inj positive measured root
  · subst h
    apply Or.inr
    exact physical_branch coordinates_5431_1 Erdos132.ElevenSpectrum.Root5431.coordinates1_checked
      PrimitiveData.primitive_5431_1 Data.r5431_1_exact PrimitiveData.matches_5431_1
      (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5431_1).1
      Erdos132.FieldTables.indexing_5431_1 (by decide +kernel) x q inj positive measured root
#print axioms physical_5431

theorem physical_5432 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5432.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5432_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5432.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5432.spectrum_checked spectrum_5432 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5432_0 Erdos132.ElevenSpectrum.Root5432.coordinates0_checked
    PrimitiveData.primitive_5432_0 Data.r5432_0_exact PrimitiveData.matches_5432_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5432_0).1
    Erdos132.FieldTables.indexing_5432_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5432

theorem physical_5433 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5433.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5433_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5433.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5433.spectrum_checked spectrum_5433 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5433_0 Erdos132.ElevenSpectrum.Root5433.coordinates0_checked
    PrimitiveData.primitive_5433_0 Data.r5433_0_exact PrimitiveData.matches_5433_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5433_0).1
    Erdos132.FieldTables.indexing_5433_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5433

end Erdos132.FieldReparam.Gram
