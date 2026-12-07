import FieldGramNormalized
import FieldGramPage06
import FieldRegisteredPage06

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5410 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5410.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5410_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5410.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5410.spectrum_checked spectrum_5410 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5410_0 Erdos132.ElevenSpectrum.Root5410.coordinates0_checked
    PrimitiveData.primitive_5410_0 Data.r5410_0_exact PrimitiveData.matches_5410_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5410_0).1
    Erdos132.FieldTables.indexing_5410_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5410

theorem physical_5411 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5411.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5411_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5411.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5411.spectrum_checked spectrum_5411 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5411_0 Erdos132.ElevenSpectrum.Root5411.coordinates0_checked
    PrimitiveData.primitive_5411_0 Data.r5411_0_exact PrimitiveData.matches_5411_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5411_0).1
    Erdos132.FieldTables.indexing_5411_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5411

theorem physical_5412 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5412.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5412_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5412.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5412.spectrum_checked spectrum_5412 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5412_0 Erdos132.ElevenSpectrum.Root5412.coordinates0_checked
    PrimitiveData.primitive_5412_0 Data.r5412_0_exact PrimitiveData.matches_5412_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5412_0).1
    Erdos132.FieldTables.indexing_5412_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5412

theorem physical_5413 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5413.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5413_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5413.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5413.spectrum_checked spectrum_5413 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5413_0 Erdos132.ElevenSpectrum.Root5413.coordinates0_checked
    PrimitiveData.primitive_5413_0 Data.r5413_0_exact PrimitiveData.matches_5413_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5413_0).1
    Erdos132.FieldTables.indexing_5413_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5413

theorem physical_5414 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5414.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5414_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5414.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5414.spectrum_checked spectrum_5414 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5414_0 Erdos132.ElevenSpectrum.Root5414.coordinates0_checked
    PrimitiveData.primitive_5414_0 Data.r5414_0_exact PrimitiveData.matches_5414_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5414_0).1
    Erdos132.FieldTables.indexing_5414_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5414

theorem physical_5415 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5415.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5415_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5415.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5415.spectrum_checked spectrum_5415 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5415_0 Erdos132.ElevenSpectrum.Root5415.coordinates0_checked
    PrimitiveData.primitive_5415_0 Data.r5415_0_exact PrimitiveData.matches_5415_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5415_0).1
    Erdos132.FieldTables.indexing_5415_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5415

theorem physical_5416 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5416.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5416_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5416.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5416.spectrum_checked spectrum_5416 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5416_0 Erdos132.ElevenSpectrum.Root5416.coordinates0_checked
    PrimitiveData.primitive_5416_0 Data.r5416_0_exact PrimitiveData.matches_5416_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5416_0).1
    Erdos132.FieldTables.indexing_5416_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5416

theorem physical_5417 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5417.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5417_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5417.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5417.spectrum_checked spectrum_5417 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5417_0 Erdos132.ElevenSpectrum.Root5417.coordinates0_checked
    PrimitiveData.primitive_5417_0 Data.r5417_0_exact PrimitiveData.matches_5417_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5417_0).1
    Erdos132.FieldTables.indexing_5417_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5417

end Erdos132.FieldReparam.Gram
