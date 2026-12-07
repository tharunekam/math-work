import FieldGramNormalized
import FieldGramPage02
import FieldRegisteredPage02

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5377 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5377.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5377_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5377.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5377.spectrum_checked spectrum_5377 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5377_0 Erdos132.ElevenSpectrum.Root5377.coordinates0_checked
    PrimitiveData.primitive_5377_0 Data.r5377_0_exact PrimitiveData.matches_5377_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5377_0).1
    Erdos132.FieldTables.indexing_5377_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5377

theorem physical_5378 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5378.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5378_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5378.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5378.spectrum_checked spectrum_5378 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5378_0 Erdos132.ElevenSpectrum.Root5378.coordinates0_checked
    PrimitiveData.primitive_5378_0 Data.r5378_0_exact PrimitiveData.matches_5378_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5378_0).1
    Erdos132.FieldTables.indexing_5378_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5378

theorem physical_5379 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5379.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5379_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5379.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5379.spectrum_checked spectrum_5379 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5379_0 Erdos132.ElevenSpectrum.Root5379.coordinates0_checked
    PrimitiveData.primitive_5379_0 Data.r5379_0_exact PrimitiveData.matches_5379_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5379_0).1
    Erdos132.FieldTables.indexing_5379_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5379

theorem physical_5380 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5380.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5380_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5380.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5380.spectrum_checked spectrum_5380 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5380_0 Erdos132.ElevenSpectrum.Root5380.coordinates0_checked
    PrimitiveData.primitive_5380_0 Data.r5380_0_exact PrimitiveData.matches_5380_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5380_0).1
    Erdos132.FieldTables.indexing_5380_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5380

theorem physical_5381 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5381.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5381_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5381.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5381.spectrum_checked spectrum_5381 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5381_0 Erdos132.ElevenSpectrum.Root5381.coordinates0_checked
    PrimitiveData.primitive_5381_0 Data.r5381_0_exact PrimitiveData.matches_5381_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5381_0).1
    Erdos132.FieldTables.indexing_5381_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5381

theorem physical_5382 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5382.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5382_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5382.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5382.spectrum_checked spectrum_5382 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5382_0 Erdos132.ElevenSpectrum.Root5382.coordinates0_checked
    PrimitiveData.primitive_5382_0 Data.r5382_0_exact PrimitiveData.matches_5382_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5382_0).1
    Erdos132.FieldTables.indexing_5382_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5382

theorem physical_5383 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5383.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5383_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5383.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5383.spectrum_checked spectrum_5383 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5383_0 Erdos132.ElevenSpectrum.Root5383.coordinates0_checked
    PrimitiveData.primitive_5383_0 Data.r5383_0_exact PrimitiveData.matches_5383_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5383_0).1
    Erdos132.FieldTables.indexing_5383_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5383

theorem physical_5384 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5384.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5384_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5384.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5384.spectrum_checked spectrum_5384 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5384_0 Erdos132.ElevenSpectrum.Root5384.coordinates0_checked
    PrimitiveData.primitive_5384_0 Data.r5384_0_exact PrimitiveData.matches_5384_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5384_0).1
    Erdos132.FieldTables.indexing_5384_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5384

end Erdos132.FieldReparam.Gram
