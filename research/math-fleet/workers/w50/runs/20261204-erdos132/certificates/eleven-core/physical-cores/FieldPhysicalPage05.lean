import FieldGramNormalized
import FieldGramPage05
import FieldRegisteredPage05

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5402 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5402.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5402_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5402.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5402.spectrum_checked spectrum_5402 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5402_0 Erdos132.ElevenSpectrum.Root5402.coordinates0_checked
    PrimitiveData.primitive_5402_0 Data.r5402_0_exact PrimitiveData.matches_5402_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5402_0).1
    Erdos132.FieldTables.indexing_5402_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5402

theorem physical_5403 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5403.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5403_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5403.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5403.spectrum_checked spectrum_5403 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5403_0 Erdos132.ElevenSpectrum.Root5403.coordinates0_checked
    PrimitiveData.primitive_5403_0 Data.r5403_0_exact PrimitiveData.matches_5403_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5403_0).1
    Erdos132.FieldTables.indexing_5403_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5403

theorem physical_5404 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5404.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5404_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5404.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5404.spectrum_checked spectrum_5404 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5404_0 Erdos132.ElevenSpectrum.Root5404.coordinates0_checked
    PrimitiveData.primitive_5404_0 Data.r5404_0_exact PrimitiveData.matches_5404_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5404_0).1
    Erdos132.FieldTables.indexing_5404_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5404

theorem physical_5405 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5405.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5405_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5405.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5405.spectrum_checked spectrum_5405 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5405_0 Erdos132.ElevenSpectrum.Root5405.coordinates0_checked
    PrimitiveData.primitive_5405_0 Data.r5405_0_exact PrimitiveData.matches_5405_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5405_0).1
    Erdos132.FieldTables.indexing_5405_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5405

theorem physical_5406 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5406.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5406_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5406.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5406.spectrum_checked spectrum_5406 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5406_0 Erdos132.ElevenSpectrum.Root5406.coordinates0_checked
    PrimitiveData.primitive_5406_0 Data.r5406_0_exact PrimitiveData.matches_5406_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5406_0).1
    Erdos132.FieldTables.indexing_5406_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5406

theorem physical_5407 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5407.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5407_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5407.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5407.spectrum_checked spectrum_5407 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5407_0 Erdos132.ElevenSpectrum.Root5407.coordinates0_checked
    PrimitiveData.primitive_5407_0 Data.r5407_0_exact PrimitiveData.matches_5407_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5407_0).1
    Erdos132.FieldTables.indexing_5407_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5407

theorem physical_5408 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5408.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5408_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5408.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5408.spectrum_checked spectrum_5408 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5408_0 Erdos132.ElevenSpectrum.Root5408.coordinates0_checked
    PrimitiveData.primitive_5408_0 Data.r5408_0_exact PrimitiveData.matches_5408_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5408_0).1
    Erdos132.FieldTables.indexing_5408_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5408

theorem physical_5409 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5409.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5409_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5409.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5409.spectrum_checked spectrum_5409 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5409_0 Erdos132.ElevenSpectrum.Root5409.coordinates0_checked
    PrimitiveData.primitive_5409_0 Data.r5409_0_exact PrimitiveData.matches_5409_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5409_0).1
    Erdos132.FieldTables.indexing_5409_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5409

end Erdos132.FieldReparam.Gram
