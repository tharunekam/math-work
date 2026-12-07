import FieldGramNormalized
import FieldGramPage07
import FieldRegisteredPage07

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5418 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5418.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5418_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5418.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5418.spectrum_checked spectrum_5418 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5418_0 Erdos132.ElevenSpectrum.Root5418.coordinates0_checked
    PrimitiveData.primitive_5418_0 Data.r5418_0_exact PrimitiveData.matches_5418_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5418_0).1
    Erdos132.FieldTables.indexing_5418_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5418

theorem physical_5419 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5419.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5419_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5419.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5419.spectrum_checked spectrum_5419 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5419_0 Erdos132.ElevenSpectrum.Root5419.coordinates0_checked
    PrimitiveData.primitive_5419_0 Data.r5419_0_exact PrimitiveData.matches_5419_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5419_0).1
    Erdos132.FieldTables.indexing_5419_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5419

theorem physical_5421 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5421.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5421_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5421.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5421.spectrum_checked spectrum_5421 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5421_0 Erdos132.ElevenSpectrum.Root5421.coordinates0_checked
    PrimitiveData.primitive_5421_0 Data.r5421_0_exact PrimitiveData.matches_5421_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5421_0).1
    Erdos132.FieldTables.indexing_5421_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5421

theorem physical_5422 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5422.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5422_0 x q ∨
    NormalizedCore Erdos132.FieldSpoke.Data.r5422_1 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5422.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5422.spectrum_checked spectrum_5422 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with member|member
  · subst h
    apply Or.inl
    exact physical_branch coordinates_5422_0 Erdos132.ElevenSpectrum.Root5422.coordinates0_checked
      PrimitiveData.primitive_5422_0 Data.r5422_0_exact PrimitiveData.matches_5422_0
      (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5422_0).1
      Erdos132.FieldTables.indexing_5422_0 (by decide +kernel) x q inj positive measured root
  · subst h
    apply Or.inr
    exact physical_branch coordinates_5422_1 Erdos132.ElevenSpectrum.Root5422.coordinates1_checked
      PrimitiveData.primitive_5422_1 Data.r5422_1_exact PrimitiveData.matches_5422_1
      (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5422_1).1
      Erdos132.FieldTables.indexing_5422_1 (by decide +kernel) x q inj positive measured root
#print axioms physical_5422

theorem physical_5423 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5423.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5423_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5423.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5423.spectrum_checked spectrum_5423 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5423_0 Erdos132.ElevenSpectrum.Root5423.coordinates0_checked
    PrimitiveData.primitive_5423_0 Data.r5423_0_exact PrimitiveData.matches_5423_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5423_0).1
    Erdos132.FieldTables.indexing_5423_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5423

theorem physical_5424 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5424.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5424_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5424.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5424.spectrum_checked spectrum_5424 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5424_0 Erdos132.ElevenSpectrum.Root5424.coordinates0_checked
    PrimitiveData.primitive_5424_0 Data.r5424_0_exact PrimitiveData.matches_5424_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5424_0).1
    Erdos132.FieldTables.indexing_5424_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5424

theorem physical_5425 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5425.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5425_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5425.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5425.spectrum_checked spectrum_5425 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5425_0 Erdos132.ElevenSpectrum.Root5425.coordinates0_checked
    PrimitiveData.primitive_5425_0 Data.r5425_0_exact PrimitiveData.matches_5425_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5425_0).1
    Erdos132.FieldTables.indexing_5425_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5425

end Erdos132.FieldReparam.Gram
