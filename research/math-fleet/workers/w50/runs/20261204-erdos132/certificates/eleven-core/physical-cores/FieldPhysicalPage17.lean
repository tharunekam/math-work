import FieldGramNormalized
import FieldGramPage17
import FieldRegisteredPage17

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5502 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5502.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5502_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5502.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5502.spectrum_checked spectrum_5502 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5502_0 Erdos132.ElevenSpectrum.Root5502.coordinates0_checked
    PrimitiveData.primitive_5502_0 Data.r5502_0_exact PrimitiveData.matches_5502_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5502_0).1
    Erdos132.FieldTables.indexing_5502_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5502

theorem physical_5503 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5503.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5503_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5503.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5503.spectrum_checked spectrum_5503 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5503_0 Erdos132.ElevenSpectrum.Root5503.coordinates0_checked
    PrimitiveData.primitive_5503_0 Data.r5503_0_exact PrimitiveData.matches_5503_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5503_0).1
    Erdos132.FieldTables.indexing_5503_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5503

theorem physical_5504 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5504.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5504_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5504.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5504.spectrum_checked spectrum_5504 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5504_0 Erdos132.ElevenSpectrum.Root5504.coordinates0_checked
    PrimitiveData.primitive_5504_0 Data.r5504_0_exact PrimitiveData.matches_5504_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5504_0).1
    Erdos132.FieldTables.indexing_5504_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5504

theorem physical_5505 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5505.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5505_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5505.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5505.spectrum_checked spectrum_5505 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5505_0 Erdos132.ElevenSpectrum.Root5505.coordinates0_checked
    PrimitiveData.primitive_5505_0 Data.r5505_0_exact PrimitiveData.matches_5505_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5505_0).1
    Erdos132.FieldTables.indexing_5505_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5505

theorem physical_5506 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5506.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5506_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5506.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5506.spectrum_checked spectrum_5506 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5506_0 Erdos132.ElevenSpectrum.Root5506.coordinates0_checked
    PrimitiveData.primitive_5506_0 Data.r5506_0_exact PrimitiveData.matches_5506_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5506_0).1
    Erdos132.FieldTables.indexing_5506_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5506

theorem physical_5507 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 8, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5507.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5507_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5507.spectrum) (n:=8)
    (by decide) Erdos132.ElevenSpectrum.Root5507.spectrum_checked spectrum_5507 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5507_0 Erdos132.ElevenSpectrum.Root5507.coordinates0_checked
    PrimitiveData.primitive_5507_0 Data.r5507_0_exact PrimitiveData.matches_5507_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5507_0).1
    Erdos132.FieldTables.indexing_5507_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5507

theorem physical_5508 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 8, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5508.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5508_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5508.spectrum) (n:=8)
    (by decide) Erdos132.ElevenSpectrum.Root5508.spectrum_checked spectrum_5508 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5508_0 Erdos132.ElevenSpectrum.Root5508.coordinates0_checked
    PrimitiveData.primitive_5508_0 Data.r5508_0_exact PrimitiveData.matches_5508_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5508_0).1
    Erdos132.FieldTables.indexing_5508_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5508

theorem physical_5509 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 8, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5509.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5509_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5509.spectrum) (n:=8)
    (by decide) Erdos132.ElevenSpectrum.Root5509.spectrum_checked spectrum_5509 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5509_0 Erdos132.ElevenSpectrum.Root5509.coordinates0_checked
    PrimitiveData.primitive_5509_0 Data.r5509_0_exact PrimitiveData.matches_5509_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5509_0).1
    Erdos132.FieldTables.indexing_5509_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5509

end Erdos132.FieldReparam.Gram
