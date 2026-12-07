import FieldGramNormalized
import FieldGramPage14
import FieldRegisteredPage14

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5477 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5477.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5477_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5477.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5477.spectrum_checked spectrum_5477 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5477_0 Erdos132.ElevenSpectrum.Root5477.coordinates0_checked
    PrimitiveData.primitive_5477_0 Data.r5477_0_exact PrimitiveData.matches_5477_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5477_0).1
    Erdos132.FieldTables.indexing_5477_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5477

theorem physical_5478 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5478.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5478_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5478.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5478.spectrum_checked spectrum_5478 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5478_0 Erdos132.ElevenSpectrum.Root5478.coordinates0_checked
    PrimitiveData.primitive_5478_0 Data.r5478_0_exact PrimitiveData.matches_5478_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5478_0).1
    Erdos132.FieldTables.indexing_5478_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5478

theorem physical_5479 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5479.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5479_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5479.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5479.spectrum_checked spectrum_5479 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5479_0 Erdos132.ElevenSpectrum.Root5479.coordinates0_checked
    PrimitiveData.primitive_5479_0 Data.r5479_0_exact PrimitiveData.matches_5479_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5479_0).1
    Erdos132.FieldTables.indexing_5479_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5479

theorem physical_5480 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5480.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5480_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5480.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5480.spectrum_checked spectrum_5480 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5480_0 Erdos132.ElevenSpectrum.Root5480.coordinates0_checked
    PrimitiveData.primitive_5480_0 Data.r5480_0_exact PrimitiveData.matches_5480_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5480_0).1
    Erdos132.FieldTables.indexing_5480_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5480

theorem physical_5481 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5481.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5481_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5481.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5481.spectrum_checked spectrum_5481 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5481_0 Erdos132.ElevenSpectrum.Root5481.coordinates0_checked
    PrimitiveData.primitive_5481_0 Data.r5481_0_exact PrimitiveData.matches_5481_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5481_0).1
    Erdos132.FieldTables.indexing_5481_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5481

theorem physical_5482 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5482.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5482_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5482.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5482.spectrum_checked spectrum_5482 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5482_0 Erdos132.ElevenSpectrum.Root5482.coordinates0_checked
    PrimitiveData.primitive_5482_0 Data.r5482_0_exact PrimitiveData.matches_5482_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5482_0).1
    Erdos132.FieldTables.indexing_5482_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5482

theorem physical_5484 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5484.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5484_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5484.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5484.spectrum_checked spectrum_5484 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5484_0 Erdos132.ElevenSpectrum.Root5484.coordinates0_checked
    PrimitiveData.primitive_5484_0 Data.r5484_0_exact PrimitiveData.matches_5484_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5484_0).1
    Erdos132.FieldTables.indexing_5484_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5484

theorem physical_5485 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5485.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5485_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5485.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5485.spectrum_checked spectrum_5485 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5485_0 Erdos132.ElevenSpectrum.Root5485.coordinates0_checked
    PrimitiveData.primitive_5485_0 Data.r5485_0_exact PrimitiveData.matches_5485_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5485_0).1
    Erdos132.FieldTables.indexing_5485_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5485

end Erdos132.FieldReparam.Gram
