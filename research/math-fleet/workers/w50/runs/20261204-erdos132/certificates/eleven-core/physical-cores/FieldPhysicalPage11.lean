import FieldGramNormalized
import FieldGramPage11
import FieldRegisteredPage11

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5452 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5452.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5452_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5452.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5452.spectrum_checked spectrum_5452 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5452_0 Erdos132.ElevenSpectrum.Root5452.coordinates0_checked
    PrimitiveData.primitive_5452_0 Data.r5452_0_exact PrimitiveData.matches_5452_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5452_0).1
    Erdos132.FieldTables.indexing_5452_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5452

theorem physical_5454 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5454.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5454_0 x q ∨
    NormalizedCore Erdos132.FieldSpoke.Data.r5454_1 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5454.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5454.spectrum_checked spectrum_5454 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with member|member
  · subst h
    apply Or.inl
    exact physical_branch coordinates_5454_0 Erdos132.ElevenSpectrum.Root5454.coordinates0_checked
      PrimitiveData.primitive_5454_0 Data.r5454_0_exact PrimitiveData.matches_5454_0
      (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5454_0).1
      Erdos132.FieldTables.indexing_5454_0 (by decide +kernel) x q inj positive measured root
  · subst h
    apply Or.inr
    exact physical_branch coordinates_5454_1 Erdos132.ElevenSpectrum.Root5454.coordinates1_checked
      PrimitiveData.primitive_5454_1 Data.r5454_1_exact PrimitiveData.matches_5454_1
      (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5454_1).1
      Erdos132.FieldTables.indexing_5454_1 (by decide +kernel) x q inj positive measured root
#print axioms physical_5454

theorem physical_5455 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5455.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5455_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5455.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5455.spectrum_checked spectrum_5455 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5455_0 Erdos132.ElevenSpectrum.Root5455.coordinates0_checked
    PrimitiveData.primitive_5455_0 Data.r5455_0_exact PrimitiveData.matches_5455_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5455_0).1
    Erdos132.FieldTables.indexing_5455_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5455

theorem physical_5456 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5456.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5456_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5456.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5456.spectrum_checked spectrum_5456 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5456_0 Erdos132.ElevenSpectrum.Root5456.coordinates0_checked
    PrimitiveData.primitive_5456_0 Data.r5456_0_exact PrimitiveData.matches_5456_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5456_0).1
    Erdos132.FieldTables.indexing_5456_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5456

theorem physical_5457 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5457.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5457_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5457.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5457.spectrum_checked spectrum_5457 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5457_0 Erdos132.ElevenSpectrum.Root5457.coordinates0_checked
    PrimitiveData.primitive_5457_0 Data.r5457_0_exact PrimitiveData.matches_5457_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5457_0).1
    Erdos132.FieldTables.indexing_5457_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5457

theorem physical_5458 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5458.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5458_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5458.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5458.spectrum_checked spectrum_5458 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5458_0 Erdos132.ElevenSpectrum.Root5458.coordinates0_checked
    PrimitiveData.primitive_5458_0 Data.r5458_0_exact PrimitiveData.matches_5458_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5458_0).1
    Erdos132.FieldTables.indexing_5458_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5458

end Erdos132.FieldReparam.Gram
