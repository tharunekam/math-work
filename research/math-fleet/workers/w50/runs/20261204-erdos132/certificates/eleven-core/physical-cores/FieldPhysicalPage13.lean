import FieldGramNormalized
import FieldGramPage13
import FieldRegisteredPage13

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5466 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5466.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5466_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5466.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5466.spectrum_checked spectrum_5466 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5466_0 Erdos132.ElevenSpectrum.Root5466.coordinates0_checked
    PrimitiveData.primitive_5466_0 Data.r5466_0_exact PrimitiveData.matches_5466_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5466_0).1
    Erdos132.FieldTables.indexing_5466_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5466

theorem physical_5467 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5467.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5467_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5467.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5467.spectrum_checked spectrum_5467 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5467_0 Erdos132.ElevenSpectrum.Root5467.coordinates0_checked
    PrimitiveData.primitive_5467_0 Data.r5467_0_exact PrimitiveData.matches_5467_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5467_0).1
    Erdos132.FieldTables.indexing_5467_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5467

theorem physical_5468 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5468.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5468_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5468.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5468.spectrum_checked spectrum_5468 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5468_0 Erdos132.ElevenSpectrum.Root5468.coordinates0_checked
    PrimitiveData.primitive_5468_0 Data.r5468_0_exact PrimitiveData.matches_5468_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5468_0).1
    Erdos132.FieldTables.indexing_5468_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5468

theorem physical_5472 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5472.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5472_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5472.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5472.spectrum_checked spectrum_5472 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5472_0 Erdos132.ElevenSpectrum.Root5472.coordinates0_checked
    PrimitiveData.primitive_5472_0 Data.r5472_0_exact PrimitiveData.matches_5472_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5472_0).1
    Erdos132.FieldTables.indexing_5472_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5472

theorem physical_5473 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5473.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5473_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5473.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5473.spectrum_checked spectrum_5473 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5473_0 Erdos132.ElevenSpectrum.Root5473.coordinates0_checked
    PrimitiveData.primitive_5473_0 Data.r5473_0_exact PrimitiveData.matches_5473_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5473_0).1
    Erdos132.FieldTables.indexing_5473_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5473

theorem physical_5474 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5474.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5474_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5474.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5474.spectrum_checked spectrum_5474 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5474_0 Erdos132.ElevenSpectrum.Root5474.coordinates0_checked
    PrimitiveData.primitive_5474_0 Data.r5474_0_exact PrimitiveData.matches_5474_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5474_0).1
    Erdos132.FieldTables.indexing_5474_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5474

theorem physical_5475 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5475.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5475_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5475.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5475.spectrum_checked spectrum_5475 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5475_0 Erdos132.ElevenSpectrum.Root5475.coordinates0_checked
    PrimitiveData.primitive_5475_0 Data.r5475_0_exact PrimitiveData.matches_5475_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5475_0).1
    Erdos132.FieldTables.indexing_5475_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5475

theorem physical_5476 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5476.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5476_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5476.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5476.spectrum_checked spectrum_5476 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5476_0 Erdos132.ElevenSpectrum.Root5476.coordinates0_checked
    PrimitiveData.primitive_5476_0 Data.r5476_0_exact PrimitiveData.matches_5476_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5476_0).1
    Erdos132.FieldTables.indexing_5476_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5476

end Erdos132.FieldReparam.Gram
