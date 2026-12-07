import FieldGramNormalized
import FieldGramPage12
import FieldRegisteredPage12

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5459 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5459.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5459_0 x q ∨
    NormalizedCore Erdos132.FieldSpoke.Data.r5459_1 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5459.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5459.spectrum_checked spectrum_5459 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with member|member
  · subst h
    apply Or.inl
    exact physical_branch coordinates_5459_0 Erdos132.ElevenSpectrum.Root5459.coordinates0_checked
      PrimitiveData.primitive_5459_0 Data.r5459_0_exact PrimitiveData.matches_5459_0
      (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5459_0).1
      Erdos132.FieldTables.indexing_5459_0 (by decide +kernel) x q inj positive measured root
  · subst h
    apply Or.inr
    exact physical_branch coordinates_5459_1 Erdos132.ElevenSpectrum.Root5459.coordinates1_checked
      PrimitiveData.primitive_5459_1 Data.r5459_1_exact PrimitiveData.matches_5459_1
      (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5459_1).1
      Erdos132.FieldTables.indexing_5459_1 (by decide +kernel) x q inj positive measured root
#print axioms physical_5459

theorem physical_5460 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5460.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5460_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5460.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5460.spectrum_checked spectrum_5460 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5460_0 Erdos132.ElevenSpectrum.Root5460.coordinates0_checked
    PrimitiveData.primitive_5460_0 Data.r5460_0_exact PrimitiveData.matches_5460_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5460_0).1
    Erdos132.FieldTables.indexing_5460_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5460

theorem physical_5461 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5461.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5461_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5461.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5461.spectrum_checked spectrum_5461 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5461_0 Erdos132.ElevenSpectrum.Root5461.coordinates0_checked
    PrimitiveData.primitive_5461_0 Data.r5461_0_exact PrimitiveData.matches_5461_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5461_0).1
    Erdos132.FieldTables.indexing_5461_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5461

theorem physical_5462 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5462.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5462_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5462.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5462.spectrum_checked spectrum_5462 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5462_0 Erdos132.ElevenSpectrum.Root5462.coordinates0_checked
    PrimitiveData.primitive_5462_0 Data.r5462_0_exact PrimitiveData.matches_5462_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5462_0).1
    Erdos132.FieldTables.indexing_5462_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5462

theorem physical_5463 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5463.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5463_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5463.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5463.spectrum_checked spectrum_5463 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5463_0 Erdos132.ElevenSpectrum.Root5463.coordinates0_checked
    PrimitiveData.primitive_5463_0 Data.r5463_0_exact PrimitiveData.matches_5463_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5463_0).1
    Erdos132.FieldTables.indexing_5463_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5463

theorem physical_5464 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5464.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5464_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5464.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5464.spectrum_checked spectrum_5464 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5464_0 Erdos132.ElevenSpectrum.Root5464.coordinates0_checked
    PrimitiveData.primitive_5464_0 Data.r5464_0_exact PrimitiveData.matches_5464_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5464_0).1
    Erdos132.FieldTables.indexing_5464_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5464

theorem physical_5465 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5465.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5465_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5465.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5465.spectrum_checked spectrum_5465 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5465_0 Erdos132.ElevenSpectrum.Root5465.coordinates0_checked
    PrimitiveData.primitive_5465_0 Data.r5465_0_exact PrimitiveData.matches_5465_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5465_0).1
    Erdos132.FieldTables.indexing_5465_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5465

end Erdos132.FieldReparam.Gram
