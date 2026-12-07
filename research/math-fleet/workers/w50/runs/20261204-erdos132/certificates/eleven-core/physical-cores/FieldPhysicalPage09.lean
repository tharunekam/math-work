import FieldGramNormalized
import FieldGramPage09
import FieldRegisteredPage09

namespace Erdos132.FieldReparam.Gram
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem physical_5434 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5434.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5434_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5434.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5434.spectrum_checked spectrum_5434 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5434_0 Erdos132.ElevenSpectrum.Root5434.coordinates0_checked
    PrimitiveData.primitive_5434_0 Data.r5434_0_exact PrimitiveData.matches_5434_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5434_0).1
    Erdos132.FieldTables.indexing_5434_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5434

theorem physical_5435 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5435.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5435_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5435.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5435.spectrum_checked spectrum_5435 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5435_0 Erdos132.ElevenSpectrum.Root5435.coordinates0_checked
    PrimitiveData.primitive_5435_0 Data.r5435_0_exact PrimitiveData.matches_5435_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5435_0).1
    Erdos132.FieldTables.indexing_5435_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5435

theorem physical_5436 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5436.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5436_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5436.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5436.spectrum_checked spectrum_5436 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5436_0 Erdos132.ElevenSpectrum.Root5436.coordinates0_checked
    PrimitiveData.primitive_5436_0 Data.r5436_0_exact PrimitiveData.matches_5436_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5436_0).1
    Erdos132.FieldTables.indexing_5436_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5436

theorem physical_5437 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5437.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5437_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5437.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5437.spectrum_checked spectrum_5437 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5437_0 Erdos132.ElevenSpectrum.Root5437.coordinates0_checked
    PrimitiveData.primitive_5437_0 Data.r5437_0_exact PrimitiveData.matches_5437_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5437_0).1
    Erdos132.FieldTables.indexing_5437_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5437

theorem physical_5438 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5438.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5438_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5438.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5438.spectrum_checked spectrum_5438 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5438_0 Erdos132.ElevenSpectrum.Root5438.coordinates0_checked
    PrimitiveData.primitive_5438_0 Data.r5438_0_exact PrimitiveData.matches_5438_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5438_0).1
    Erdos132.FieldTables.indexing_5438_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5438

theorem physical_5439 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5439.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5439_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5439.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5439.spectrum_checked spectrum_5439 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5439_0 Erdos132.ElevenSpectrum.Root5439.coordinates0_checked
    PrimitiveData.primitive_5439_0 Data.r5439_0_exact PrimitiveData.matches_5439_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5439_0).1
    Erdos132.FieldTables.indexing_5439_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5439

theorem physical_5440 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5440.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5440_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5440.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5440.spectrum_checked spectrum_5440 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5440_0 Erdos132.ElevenSpectrum.Root5440.coordinates0_checked
    PrimitiveData.primitive_5440_0 Data.r5440_0_exact PrimitiveData.matches_5440_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5440_0).1
    Erdos132.FieldTables.indexing_5440_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5440

theorem physical_5441 (x : Nat → Plane) (q : Fin 4 → ℝ) (inj : Function.Injective q)
    (positive : ∀ c, 0<q c) (measured : ∀ i j : Fin 6, i<j →
      sqDist (x i.val) (x j.val)=q (colour (k:=4) Erdos132.ElevenSpectrum.Root5441.spectrum.word i j)) :
    NormalizedCore Erdos132.FieldSpoke.Data.r5441_0 x q := by
  obtain ⟨h,member,root⟩ := physical_choice (s:=Erdos132.ElevenSpectrum.Root5441.spectrum) (n:=6)
    (by decide) Erdos132.ElevenSpectrum.Root5441.spectrum_checked spectrum_5441 (fun i => x i.val) q inj positive measured
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  subst h
  exact physical_branch coordinates_5441_0 Erdos132.ElevenSpectrum.Root5441.coordinates0_checked
    PrimitiveData.primitive_5441_0 Data.r5441_0_exact PrimitiveData.matches_5441_0
    (Erdos132.FieldSpoke.AnchorCover.coefficients Erdos132.FieldTables.anchors_5441_0).1
    Erdos132.FieldTables.indexing_5441_0 (by decide +kernel) x q inj positive measured root
#print axioms physical_5441

end Erdos132.FieldReparam.Gram
