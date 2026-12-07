import FieldGramNormalized
import FieldGramPage03
import FieldRegisteredPage03

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5385 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5385.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5385_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5385.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5385.spectrum_checked spectrum_5385 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5385_0 Erdos132.ElevenSpectrum.Root5385.coordinates0_checked
    PrimitiveData.primitive_5385_0 Data.r5385_0_exact PrimitiveData.matches_5385_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5385_0).1
    Erdos132.FieldTables.indexing_5385_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5385

theorem physical_5386 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5386.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5386_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5386.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5386.spectrum_checked spectrum_5386 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5386_0 Erdos132.ElevenSpectrum.Root5386.coordinates0_checked
    PrimitiveData.primitive_5386_0 Data.r5386_0_exact PrimitiveData.matches_5386_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5386_0).1
    Erdos132.FieldTables.indexing_5386_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5386

theorem physical_5387 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5387.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5387_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5387.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5387.spectrum_checked spectrum_5387 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5387_0 Erdos132.ElevenSpectrum.Root5387.coordinates0_checked
    PrimitiveData.primitive_5387_0 Data.r5387_0_exact PrimitiveData.matches_5387_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5387_0).1
    Erdos132.FieldTables.indexing_5387_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5387

theorem physical_5388 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5388.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5388_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5388.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5388.spectrum_checked spectrum_5388 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5388_0 Erdos132.ElevenSpectrum.Root5388.coordinates0_checked
    PrimitiveData.primitive_5388_0 Data.r5388_0_exact PrimitiveData.matches_5388_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5388_0).1
    Erdos132.FieldTables.indexing_5388_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5388

theorem physical_5389 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5389.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5389_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5389.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5389.spectrum_checked spectrum_5389 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5389_0 Erdos132.ElevenSpectrum.Root5389.coordinates0_checked
    PrimitiveData.primitive_5389_0 Data.r5389_0_exact PrimitiveData.matches_5389_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5389_0).1
    Erdos132.FieldTables.indexing_5389_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5389

theorem physical_5390 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5390.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5390_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5390.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5390.spectrum_checked spectrum_5390 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5390_0 Erdos132.ElevenSpectrum.Root5390.coordinates0_checked
    PrimitiveData.primitive_5390_0 Data.r5390_0_exact PrimitiveData.matches_5390_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5390_0).1
    Erdos132.FieldTables.indexing_5390_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5390

theorem physical_5391 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5391.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5391_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5391.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5391.spectrum_checked spectrum_5391 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5391_0 Erdos132.ElevenSpectrum.Root5391.coordinates0_checked
    PrimitiveData.primitive_5391_0 Data.r5391_0_exact PrimitiveData.matches_5391_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5391_0).1
    Erdos132.FieldTables.indexing_5391_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5391

theorem physical_5392 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5392.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5392_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5392.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5392.spectrum_checked spectrum_5392 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5392_0 Erdos132.ElevenSpectrum.Root5392.coordinates0_checked
    PrimitiveData.primitive_5392_0 Data.r5392_0_exact PrimitiveData.matches_5392_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5392_0).1
    Erdos132.FieldTables.indexing_5392_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5392

end Erdos132.FieldReparam.Gram
