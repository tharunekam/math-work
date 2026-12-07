import FieldGramNormalized
import FieldGramPage19
import FieldRegisteredPage19

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5518 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 8, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5518.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5518_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5518.spectrum) (n:=8)
    (by decide) Erdos132.ElevenSpectrum.Root5518.spectrum_checked spectrum_5518 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5518_0 Erdos132.ElevenSpectrum.Root5518.coordinates0_checked
    PrimitiveData.primitive_5518_0 Data.r5518_0_exact PrimitiveData.matches_5518_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5518_0).1
    Erdos132.FieldTables.indexing_5518_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5518

theorem physical_5519 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 8, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5519.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5519_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5519.spectrum) (n:=8)
    (by decide) Erdos132.ElevenSpectrum.Root5519.spectrum_checked spectrum_5519 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5519_0 Erdos132.ElevenSpectrum.Root5519.coordinates0_checked
    PrimitiveData.primitive_5519_0 Data.r5519_0_exact PrimitiveData.matches_5519_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5519_0).1
    Erdos132.FieldTables.indexing_5519_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5519

theorem physical_5520 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 8, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5520.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5520_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5520.spectrum) (n:=8)
    (by decide) Erdos132.ElevenSpectrum.Root5520.spectrum_checked spectrum_5520 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5520_0 Erdos132.ElevenSpectrum.Root5520.coordinates0_checked
    PrimitiveData.primitive_5520_0 Data.r5520_0_exact PrimitiveData.matches_5520_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5520_0).1
    Erdos132.FieldTables.indexing_5520_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5520

theorem physical_5521 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 9, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5521.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5521_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5521.spectrum) (n:=9)
    (by decide) Erdos132.ElevenSpectrum.Root5521.spectrum_checked spectrum_5521 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5521_0 Erdos132.ElevenSpectrum.Root5521.coordinates0_checked
    PrimitiveData.primitive_5521_0 Data.r5521_0_exact PrimitiveData.matches_5521_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5521_0).1
    Erdos132.FieldTables.indexing_5521_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5521

theorem physical_5522 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 9, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5522.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5522_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5522.spectrum) (n:=9)
    (by decide) Erdos132.ElevenSpectrum.Root5522.spectrum_checked spectrum_5522 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5522_0 Erdos132.ElevenSpectrum.Root5522.coordinates0_checked
    PrimitiveData.primitive_5522_0 Data.r5522_0_exact PrimitiveData.matches_5522_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5522_0).1
    Erdos132.FieldTables.indexing_5522_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5522

theorem physical_5523 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 9, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5523.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5523_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5523.spectrum) (n:=9)
    (by decide) Erdos132.ElevenSpectrum.Root5523.spectrum_checked spectrum_5523 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5523_0 Erdos132.ElevenSpectrum.Root5523.coordinates0_checked
    PrimitiveData.primitive_5523_0 Data.r5523_0_exact PrimitiveData.matches_5523_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5523_0).1
    Erdos132.FieldTables.indexing_5523_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5523

theorem physical_5524 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 9, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5524.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5524_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5524.spectrum) (n:=9)
    (by decide) Erdos132.ElevenSpectrum.Root5524.spectrum_checked spectrum_5524 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5524_0 Erdos132.ElevenSpectrum.Root5524.coordinates0_checked
    PrimitiveData.primitive_5524_0 Data.r5524_0_exact PrimitiveData.matches_5524_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5524_0).1
    Erdos132.FieldTables.indexing_5524_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5524

end Erdos132.FieldReparam.Gram
