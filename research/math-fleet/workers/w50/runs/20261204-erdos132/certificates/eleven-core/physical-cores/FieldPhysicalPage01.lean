import FieldGramNormalized
import FieldGramPage01
import FieldRegisteredPage01

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5368 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5368.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5368_0 x q ∨
    NormalizedCore Erdos132.FieldSpoke.Data.r5368_1 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5368.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5368.spectrum_checked spectrum_5368 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with member|member
  · subst h
    apply Or.inl
    exact physical_branch coordinates_5368_0 Erdos132.ElevenSpectrum.Root5368.coordinates0_checked
      PrimitiveData.primitive_5368_0 Data.r5368_0_exact PrimitiveData.matches_5368_0
      (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5368_0).1
      Erdos132.FieldTables.indexing_5368_0 (by decide +kernel) x q inj positive measured root
  · subst h
    apply Or.inr
    exact physical_branch coordinates_5368_1 Erdos132.ElevenSpectrum.Root5368.coordinates1_checked
      PrimitiveData.primitive_5368_1 Data.r5368_1_exact PrimitiveData.matches_5368_1
      (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5368_1).1
      Erdos132.FieldTables.indexing_5368_1 (by decide +kernel) x q inj positive measured root
#print axioms physical_5368

theorem physical_5369 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5369.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5369_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5369.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5369.spectrum_checked spectrum_5369 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5369_0 Erdos132.ElevenSpectrum.Root5369.coordinates0_checked
    PrimitiveData.primitive_5369_0 Data.r5369_0_exact PrimitiveData.matches_5369_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5369_0).1
    Erdos132.FieldTables.indexing_5369_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5369

theorem physical_5371 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5371.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5371_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5371.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5371.spectrum_checked spectrum_5371 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5371_0 Erdos132.ElevenSpectrum.Root5371.coordinates0_checked
    PrimitiveData.primitive_5371_0 Data.r5371_0_exact PrimitiveData.matches_5371_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5371_0).1
    Erdos132.FieldTables.indexing_5371_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5371

theorem physical_5372 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5372.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5372_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5372.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5372.spectrum_checked spectrum_5372 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5372_0 Erdos132.ElevenSpectrum.Root5372.coordinates0_checked
    PrimitiveData.primitive_5372_0 Data.r5372_0_exact PrimitiveData.matches_5372_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5372_0).1
    Erdos132.FieldTables.indexing_5372_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5372

theorem physical_5374 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5374.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5374_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5374.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5374.spectrum_checked spectrum_5374 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5374_0 Erdos132.ElevenSpectrum.Root5374.coordinates0_checked
    PrimitiveData.primitive_5374_0 Data.r5374_0_exact PrimitiveData.matches_5374_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5374_0).1
    Erdos132.FieldTables.indexing_5374_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5374

theorem physical_5375 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5375.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5375_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5375.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5375.spectrum_checked spectrum_5375 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5375_0 Erdos132.ElevenSpectrum.Root5375.coordinates0_checked
    PrimitiveData.primitive_5375_0 Data.r5375_0_exact PrimitiveData.matches_5375_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5375_0).1
    Erdos132.FieldTables.indexing_5375_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5375

theorem physical_5376 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5376.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5376_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5376.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5376.spectrum_checked spectrum_5376 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5376_0 Erdos132.ElevenSpectrum.Root5376.coordinates0_checked
    PrimitiveData.primitive_5376_0 Data.r5376_0_exact PrimitiveData.matches_5376_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5376_0).1
    Erdos132.FieldTables.indexing_5376_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5376

end Erdos132.FieldReparam.Gram
