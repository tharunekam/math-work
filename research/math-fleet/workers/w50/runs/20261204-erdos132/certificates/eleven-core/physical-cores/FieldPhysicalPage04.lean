import FieldGramNormalized
import FieldGramPage04
import FieldRegisteredPage04

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5393 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5393.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5393_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5393.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5393.spectrum_checked spectrum_5393 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5393_0 Erdos132.ElevenSpectrum.Root5393.coordinates0_checked
    PrimitiveData.primitive_5393_0 Data.r5393_0_exact PrimitiveData.matches_5393_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5393_0).1
    Erdos132.FieldTables.indexing_5393_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5393

theorem physical_5394 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5394.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5394_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5394.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5394.spectrum_checked spectrum_5394 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5394_0 Erdos132.ElevenSpectrum.Root5394.coordinates0_checked
    PrimitiveData.primitive_5394_0 Data.r5394_0_exact PrimitiveData.matches_5394_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5394_0).1
    Erdos132.FieldTables.indexing_5394_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5394

theorem physical_5395 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5395.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5395_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5395.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5395.spectrum_checked spectrum_5395 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5395_0 Erdos132.ElevenSpectrum.Root5395.coordinates0_checked
    PrimitiveData.primitive_5395_0 Data.r5395_0_exact PrimitiveData.matches_5395_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5395_0).1
    Erdos132.FieldTables.indexing_5395_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5395

theorem physical_5396 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5396.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5396_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5396.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5396.spectrum_checked spectrum_5396 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5396_0 Erdos132.ElevenSpectrum.Root5396.coordinates0_checked
    PrimitiveData.primitive_5396_0 Data.r5396_0_exact PrimitiveData.matches_5396_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5396_0).1
    Erdos132.FieldTables.indexing_5396_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5396

theorem physical_5397 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5397.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5397_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5397.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5397.spectrum_checked spectrum_5397 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5397_0 Erdos132.ElevenSpectrum.Root5397.coordinates0_checked
    PrimitiveData.primitive_5397_0 Data.r5397_0_exact PrimitiveData.matches_5397_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5397_0).1
    Erdos132.FieldTables.indexing_5397_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5397

theorem physical_5398 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5398.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5398_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5398.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5398.spectrum_checked spectrum_5398 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5398_0 Erdos132.ElevenSpectrum.Root5398.coordinates0_checked
    PrimitiveData.primitive_5398_0 Data.r5398_0_exact PrimitiveData.matches_5398_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5398_0).1
    Erdos132.FieldTables.indexing_5398_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5398

theorem physical_5399 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5399.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5399_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5399.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5399.spectrum_checked spectrum_5399 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5399_0 Erdos132.ElevenSpectrum.Root5399.coordinates0_checked
    PrimitiveData.primitive_5399_0 Data.r5399_0_exact PrimitiveData.matches_5399_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5399_0).1
    Erdos132.FieldTables.indexing_5399_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5399

theorem physical_5400 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5400.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5400_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5400.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5400.spectrum_checked spectrum_5400 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5400_0 Erdos132.ElevenSpectrum.Root5400.coordinates0_checked
    PrimitiveData.primitive_5400_0 Data.r5400_0_exact PrimitiveData.matches_5400_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5400_0).1
    Erdos132.FieldTables.indexing_5400_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5400

end Erdos132.FieldReparam.Gram
