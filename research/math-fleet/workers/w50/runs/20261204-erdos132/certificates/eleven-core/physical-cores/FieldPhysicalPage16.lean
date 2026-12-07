import FieldGramNormalized
import FieldGramPage16
import FieldRegisteredPage16

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5494 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5494.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5494_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5494.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5494.spectrum_checked spectrum_5494 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5494_0 Erdos132.ElevenSpectrum.Root5494.coordinates0_checked
    PrimitiveData.primitive_5494_0 Data.r5494_0_exact PrimitiveData.matches_5494_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5494_0).1
    Erdos132.FieldTables.indexing_5494_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5494

theorem physical_5495 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5495.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5495_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5495.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5495.spectrum_checked spectrum_5495 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5495_0 Erdos132.ElevenSpectrum.Root5495.coordinates0_checked
    PrimitiveData.primitive_5495_0 Data.r5495_0_exact PrimitiveData.matches_5495_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5495_0).1
    Erdos132.FieldTables.indexing_5495_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5495

theorem physical_5496 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5496.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5496_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5496.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5496.spectrum_checked spectrum_5496 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5496_0 Erdos132.ElevenSpectrum.Root5496.coordinates0_checked
    PrimitiveData.primitive_5496_0 Data.r5496_0_exact PrimitiveData.matches_5496_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5496_0).1
    Erdos132.FieldTables.indexing_5496_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5496

theorem physical_5497 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5497.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5497_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5497.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5497.spectrum_checked spectrum_5497 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5497_0 Erdos132.ElevenSpectrum.Root5497.coordinates0_checked
    PrimitiveData.primitive_5497_0 Data.r5497_0_exact PrimitiveData.matches_5497_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5497_0).1
    Erdos132.FieldTables.indexing_5497_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5497

theorem physical_5498 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5498.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5498_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5498.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5498.spectrum_checked spectrum_5498 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5498_0 Erdos132.ElevenSpectrum.Root5498.coordinates0_checked
    PrimitiveData.primitive_5498_0 Data.r5498_0_exact PrimitiveData.matches_5498_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5498_0).1
    Erdos132.FieldTables.indexing_5498_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5498

theorem physical_5499 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5499.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5499_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5499.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5499.spectrum_checked spectrum_5499 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5499_0 Erdos132.ElevenSpectrum.Root5499.coordinates0_checked
    PrimitiveData.primitive_5499_0 Data.r5499_0_exact PrimitiveData.matches_5499_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5499_0).1
    Erdos132.FieldTables.indexing_5499_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5499

theorem physical_5500 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5500.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5500_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5500.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5500.spectrum_checked spectrum_5500 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5500_0 Erdos132.ElevenSpectrum.Root5500.coordinates0_checked
    PrimitiveData.primitive_5500_0 Data.r5500_0_exact PrimitiveData.matches_5500_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5500_0).1
    Erdos132.FieldTables.indexing_5500_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5500

theorem physical_5501 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5501.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5501_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5501.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5501.spectrum_checked spectrum_5501 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5501_0 Erdos132.ElevenSpectrum.Root5501.coordinates0_checked
    PrimitiveData.primitive_5501_0 Data.r5501_0_exact PrimitiveData.matches_5501_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5501_0).1
    Erdos132.FieldTables.indexing_5501_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5501

end Erdos132.FieldReparam.Gram
