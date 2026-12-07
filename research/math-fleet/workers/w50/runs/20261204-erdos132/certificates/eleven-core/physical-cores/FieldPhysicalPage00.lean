import FieldGramNormalized
import FieldGramPage00
import FieldRegisteredPage00

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5360 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5360.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5360_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5360.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5360.spectrum_checked spectrum_5360 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5360_0 Erdos132.ElevenSpectrum.Root5360.coordinates0_checked
    PrimitiveData.primitive_5360_0 Data.r5360_0_exact PrimitiveData.matches_5360_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5360_0).1
    Erdos132.FieldTables.indexing_5360_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5360

theorem physical_5361 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5361.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5361_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5361.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5361.spectrum_checked spectrum_5361 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5361_0 Erdos132.ElevenSpectrum.Root5361.coordinates0_checked
    PrimitiveData.primitive_5361_0 Data.r5361_0_exact PrimitiveData.matches_5361_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5361_0).1
    Erdos132.FieldTables.indexing_5361_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5361

theorem physical_5362 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5362.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5362_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5362.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5362.spectrum_checked spectrum_5362 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5362_0 Erdos132.ElevenSpectrum.Root5362.coordinates0_checked
    PrimitiveData.primitive_5362_0 Data.r5362_0_exact PrimitiveData.matches_5362_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5362_0).1
    Erdos132.FieldTables.indexing_5362_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5362

theorem physical_5363 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5363.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5363_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5363.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5363.spectrum_checked spectrum_5363 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5363_0 Erdos132.ElevenSpectrum.Root5363.coordinates0_checked
    PrimitiveData.primitive_5363_0 Data.r5363_0_exact PrimitiveData.matches_5363_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5363_0).1
    Erdos132.FieldTables.indexing_5363_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5363

theorem physical_5365 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5365.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5365_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5365.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5365.spectrum_checked spectrum_5365 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5365_0 Erdos132.ElevenSpectrum.Root5365.coordinates0_checked
    PrimitiveData.primitive_5365_0 Data.r5365_0_exact PrimitiveData.matches_5365_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5365_0).1
    Erdos132.FieldTables.indexing_5365_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5365

theorem physical_5366 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5366.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5366_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5366.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5366.spectrum_checked spectrum_5366 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5366_0 Erdos132.ElevenSpectrum.Root5366.coordinates0_checked
    PrimitiveData.primitive_5366_0 Data.r5366_0_exact PrimitiveData.matches_5366_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5366_0).1
    Erdos132.FieldTables.indexing_5366_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5366

theorem physical_5367 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5367.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5367_0 x q ∨
    NormalizedCore Erdos132.FieldSpoke.Data.r5367_1 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5367.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5367.spectrum_checked spectrum_5367 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with member|member
  · subst h
    apply Or.inl
    exact physical_branch coordinates_5367_0 Erdos132.ElevenSpectrum.Root5367.coordinates0_checked
      PrimitiveData.primitive_5367_0 Data.r5367_0_exact PrimitiveData.matches_5367_0
      (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5367_0).1
      Erdos132.FieldTables.indexing_5367_0 (by decide +kernel) x q inj positive measured root
  · subst h
    apply Or.inr
    exact physical_branch coordinates_5367_1 Erdos132.ElevenSpectrum.Root5367.coordinates1_checked
      PrimitiveData.primitive_5367_1 Data.r5367_1_exact PrimitiveData.matches_5367_1
      (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5367_1).1
      Erdos132.FieldTables.indexing_5367_1 (by decide +kernel) x q inj positive measured root
#print axioms physical_5367

end Erdos132.FieldReparam.Gram
