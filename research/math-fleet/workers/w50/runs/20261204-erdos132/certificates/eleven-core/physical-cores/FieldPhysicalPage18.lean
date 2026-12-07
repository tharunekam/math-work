import FieldGramNormalized
import FieldGramPage18
import FieldRegisteredPage18

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5510 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 8, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5510.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5510_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5510.spectrum) (n:=8)
    (by decide) Erdos132.ElevenSpectrum.Root5510.spectrum_checked spectrum_5510 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5510_0 Erdos132.ElevenSpectrum.Root5510.coordinates0_checked
    PrimitiveData.primitive_5510_0 Data.r5510_0_exact PrimitiveData.matches_5510_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5510_0).1
    Erdos132.FieldTables.indexing_5510_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5510

theorem physical_5511 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 8, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5511.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5511_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5511.spectrum) (n:=8)
    (by decide) Erdos132.ElevenSpectrum.Root5511.spectrum_checked spectrum_5511 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5511_0 Erdos132.ElevenSpectrum.Root5511.coordinates0_checked
    PrimitiveData.primitive_5511_0 Data.r5511_0_exact PrimitiveData.matches_5511_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5511_0).1
    Erdos132.FieldTables.indexing_5511_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5511

theorem physical_5512 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 8, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5512.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5512_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5512.spectrum) (n:=8)
    (by decide) Erdos132.ElevenSpectrum.Root5512.spectrum_checked spectrum_5512 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5512_0 Erdos132.ElevenSpectrum.Root5512.coordinates0_checked
    PrimitiveData.primitive_5512_0 Data.r5512_0_exact PrimitiveData.matches_5512_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5512_0).1
    Erdos132.FieldTables.indexing_5512_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5512

theorem physical_5513 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 8, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5513.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5513_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5513.spectrum) (n:=8)
    (by decide) Erdos132.ElevenSpectrum.Root5513.spectrum_checked spectrum_5513 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5513_0 Erdos132.ElevenSpectrum.Root5513.coordinates0_checked
    PrimitiveData.primitive_5513_0 Data.r5513_0_exact PrimitiveData.matches_5513_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5513_0).1
    Erdos132.FieldTables.indexing_5513_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5513

theorem physical_5514 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 8, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5514.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5514_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5514.spectrum) (n:=8)
    (by decide) Erdos132.ElevenSpectrum.Root5514.spectrum_checked spectrum_5514 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5514_0 Erdos132.ElevenSpectrum.Root5514.coordinates0_checked
    PrimitiveData.primitive_5514_0 Data.r5514_0_exact PrimitiveData.matches_5514_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5514_0).1
    Erdos132.FieldTables.indexing_5514_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5514

theorem physical_5515 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 8, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5515.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5515_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5515.spectrum) (n:=8)
    (by decide) Erdos132.ElevenSpectrum.Root5515.spectrum_checked spectrum_5515 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5515_0 Erdos132.ElevenSpectrum.Root5515.coordinates0_checked
    PrimitiveData.primitive_5515_0 Data.r5515_0_exact PrimitiveData.matches_5515_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5515_0).1
    Erdos132.FieldTables.indexing_5515_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5515

theorem physical_5516 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 8, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5516.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5516_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5516.spectrum) (n:=8)
    (by decide) Erdos132.ElevenSpectrum.Root5516.spectrum_checked spectrum_5516 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5516_0 Erdos132.ElevenSpectrum.Root5516.coordinates0_checked
    PrimitiveData.primitive_5516_0 Data.r5516_0_exact PrimitiveData.matches_5516_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5516_0).1
    Erdos132.FieldTables.indexing_5516_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5516

theorem physical_5517 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 8, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5517.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5517_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5517.spectrum) (n:=8)
    (by decide) Erdos132.ElevenSpectrum.Root5517.spectrum_checked spectrum_5517 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5517_0 Erdos132.ElevenSpectrum.Root5517.coordinates0_checked
    PrimitiveData.primitive_5517_0 Data.r5517_0_exact PrimitiveData.matches_5517_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5517_0).1
    Erdos132.FieldTables.indexing_5517_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5517

end Erdos132.FieldReparam.Gram
