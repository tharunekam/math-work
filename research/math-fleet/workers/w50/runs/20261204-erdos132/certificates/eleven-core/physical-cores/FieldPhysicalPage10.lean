import FieldGramNormalized
import FieldGramPage10
import FieldGramPage11
import FieldRegisteredPage10
import FieldRegisteredPage11

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5442 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5442.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5442_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5442.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5442.spectrum_checked spectrum_5442 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5442_0 Erdos132.ElevenSpectrum.Root5442.coordinates0_checked
    PrimitiveData.primitive_5442_0 Data.r5442_0_exact PrimitiveData.matches_5442_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5442_0).1
    Erdos132.FieldTables.indexing_5442_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5442

theorem physical_5443 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5443.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5443_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5443.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5443.spectrum_checked spectrum_5443 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5443_0 Erdos132.ElevenSpectrum.Root5443.coordinates0_checked
    PrimitiveData.primitive_5443_0 Data.r5443_0_exact PrimitiveData.matches_5443_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5443_0).1
    Erdos132.FieldTables.indexing_5443_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5443

theorem physical_5444 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5444.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5444_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5444.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5444.spectrum_checked spectrum_5444 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5444_0 Erdos132.ElevenSpectrum.Root5444.coordinates0_checked
    PrimitiveData.primitive_5444_0 Data.r5444_0_exact PrimitiveData.matches_5444_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5444_0).1
    Erdos132.FieldTables.indexing_5444_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5444

theorem physical_5446 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5446.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5446_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5446.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5446.spectrum_checked spectrum_5446 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5446_0 Erdos132.ElevenSpectrum.Root5446.coordinates0_checked
    PrimitiveData.primitive_5446_0 Data.r5446_0_exact PrimitiveData.matches_5446_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5446_0).1
    Erdos132.FieldTables.indexing_5446_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5446

theorem physical_5447 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5447.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5447_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5447.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5447.spectrum_checked spectrum_5447 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5447_0 Erdos132.ElevenSpectrum.Root5447.coordinates0_checked
    PrimitiveData.primitive_5447_0 Data.r5447_0_exact PrimitiveData.matches_5447_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5447_0).1
    Erdos132.FieldTables.indexing_5447_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5447

theorem physical_5448 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5448.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5448_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5448.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5448.spectrum_checked spectrum_5448 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5448_0 Erdos132.ElevenSpectrum.Root5448.coordinates0_checked
    PrimitiveData.primitive_5448_0 Data.r5448_0_exact PrimitiveData.matches_5448_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5448_0).1
    Erdos132.FieldTables.indexing_5448_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5448

theorem physical_5449 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5449.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5449_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5449.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5449.spectrum_checked spectrum_5449 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5449_0 Erdos132.ElevenSpectrum.Root5449.coordinates0_checked
    PrimitiveData.primitive_5449_0 Data.r5449_0_exact PrimitiveData.matches_5449_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5449_0).1
    Erdos132.FieldTables.indexing_5449_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5449

theorem physical_5451 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5451.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5451_0 x q ∨
    NormalizedCore Erdos132.FieldSpoke.Data.r5451_1 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5451.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5451.spectrum_checked spectrum_5451 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with member|member
  · subst h
    apply Or.inl
    exact physical_branch coordinates_5451_0 Erdos132.ElevenSpectrum.Root5451.coordinates0_checked
      PrimitiveData.primitive_5451_0 Data.r5451_0_exact PrimitiveData.matches_5451_0
      (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5451_0).1
      Erdos132.FieldTables.indexing_5451_0 (by decide +kernel) x q inj positive measured root
  · subst h
    apply Or.inr
    exact physical_branch coordinates_5451_1 Erdos132.ElevenSpectrum.Root5451.coordinates1_checked
      PrimitiveData.primitive_5451_1 Data.r5451_1_exact PrimitiveData.matches_5451_1
      (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5451_1).1
      Erdos132.FieldTables.indexing_5451_1 (by decide +kernel) x q inj positive measured root
#print axioms physical_5451

end Erdos132.FieldReparam.Gram
