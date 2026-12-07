import FieldGramNormalized
import FieldGramPage15
import FieldRegisteredPage15

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5486 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5486.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5486_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5486.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5486.spectrum_checked spectrum_5486 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5486_0 Erdos132.ElevenSpectrum.Root5486.coordinates0_checked
    PrimitiveData.primitive_5486_0 Data.r5486_0_exact PrimitiveData.matches_5486_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5486_0).1
    Erdos132.FieldTables.indexing_5486_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5486

theorem physical_5487 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5487.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5487_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5487.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5487.spectrum_checked spectrum_5487 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5487_0 Erdos132.ElevenSpectrum.Root5487.coordinates0_checked
    PrimitiveData.primitive_5487_0 Data.r5487_0_exact PrimitiveData.matches_5487_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5487_0).1
    Erdos132.FieldTables.indexing_5487_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5487

theorem physical_5488 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5488.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5488_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5488.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5488.spectrum_checked spectrum_5488 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5488_0 Erdos132.ElevenSpectrum.Root5488.coordinates0_checked
    PrimitiveData.primitive_5488_0 Data.r5488_0_exact PrimitiveData.matches_5488_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5488_0).1
    Erdos132.FieldTables.indexing_5488_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5488

theorem physical_5489 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5489.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5489_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5489.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5489.spectrum_checked spectrum_5489 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5489_0 Erdos132.ElevenSpectrum.Root5489.coordinates0_checked
    PrimitiveData.primitive_5489_0 Data.r5489_0_exact PrimitiveData.matches_5489_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5489_0).1
    Erdos132.FieldTables.indexing_5489_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5489

theorem physical_5490 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5490.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5490_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5490.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5490.spectrum_checked spectrum_5490 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5490_0 Erdos132.ElevenSpectrum.Root5490.coordinates0_checked
    PrimitiveData.primitive_5490_0 Data.r5490_0_exact PrimitiveData.matches_5490_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5490_0).1
    Erdos132.FieldTables.indexing_5490_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5490

theorem physical_5491 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5491.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5491_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5491.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5491.spectrum_checked spectrum_5491 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5491_0 Erdos132.ElevenSpectrum.Root5491.coordinates0_checked
    PrimitiveData.primitive_5491_0 Data.r5491_0_exact PrimitiveData.matches_5491_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5491_0).1
    Erdos132.FieldTables.indexing_5491_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5491

theorem physical_5492 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5492.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5492_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5492.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5492.spectrum_checked spectrum_5492 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5492_0 Erdos132.ElevenSpectrum.Root5492.coordinates0_checked
    PrimitiveData.primitive_5492_0 Data.r5492_0_exact PrimitiveData.matches_5492_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5492_0).1
    Erdos132.FieldTables.indexing_5492_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5492

theorem physical_5493 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 7, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5493.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5493_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5493.spectrum) (n:=7)
    (by decide) Erdos132.ElevenSpectrum.Root5493.spectrum_checked spectrum_5493 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5493_0 Erdos132.ElevenSpectrum.Root5493.coordinates0_checked
    PrimitiveData.primitive_5493_0 Data.r5493_0_exact PrimitiveData.matches_5493_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5493_0).1
    Erdos132.FieldTables.indexing_5493_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5493

end Erdos132.FieldReparam.Gram
