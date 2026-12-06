import FiniteRealDifferences
import AffineRareHalf

namespace Erdos132.RealReflectionRarity

open Finset Erdos132.CollinearRare Erdos132.LongestFoldedSlope
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- In real chart coordinates, all displacement vectors realizing the same
physical distance have the same two absolute coordinate differences. -/
def ComponentRigidity (A : Finset Plane) (coord : Plane → ℝ × ℝ) : Prop :=
  ∀ e ∈ A.offDiag, ∀ h ∈ A.offDiag, dist e.1 e.2 = dist h.1 h.2 →
    ((coord e.1).1-(coord e.2).1)^2=((coord h.1).1-(coord h.2).1)^2 ∧
    ((coord e.1).2-(coord e.2).2)^2=((coord h.1).2-(coord h.2).2)^2

/-- A finite real chart with reflection rigidity admits an integer chart
with that same rigidity, irrespective of additive rank in the real coordinates. -/
theorem integer_chart (A : Finset Plane) (coord : Plane → ℝ × ℝ)
    (inj : Set.InjOn coord (A : Set Plane)) (rigid : ComponentRigidity A coord) :
    ∃ site : Plane → ℤ × ℤ, Set.InjOn site (A : Set Plane) ∧ Rigid A site := by
  classical
  let S := (A.image (fun x => (coord x).1)) ∪ (A.image (fun x => (coord x).2))
  obtain ⟨label,separates,squared⟩ := FiniteRealDifferences.squared_model S
  have first (x : Plane) (hx : x ∈ A) : (coord x).1 ∈ S :=
    mem_union_left _ (mem_image_of_mem _ hx)
  have second (x : Plane) (hx : x ∈ A) : (coord x).2 ∈ S :=
    mem_union_right _ (mem_image_of_mem _ hx)
  let site (x : Plane) := (label (coord x).1,label (coord x).2)
  refine ⟨site,?_,?_⟩
  · intro x hx y hy equal
    exact inj hx hy (Prod.ext
      (separates (first x hx) (first y hy) (congrArg Prod.fst equal))
      (separates (second x hx) (second y hy) (congrArg Prod.snd equal)))
  · intro e he h hh equal
    obtain ⟨ea,eb,_⟩ := mem_offDiag.mp he
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hh
    obtain ⟨x,y⟩ := rigid e he h hh equal
    exact ⟨squared _ (first _ ea) _ (first _ eb) _ (first _ ha) _ (first _ hb) x,
      squared _ (second _ ea) _ (second _ eb) _ (second _ ha) _ (second _ hb) y⟩

theorem half_card (A : Finset Plane) (coord : Plane → ℝ × ℝ)
    (inj : Set.InjOn coord (A : Set Plane)) (rigid : ComponentRigidity A coord) :
    A.card/2 ≤ (rareDistances A).card := by
  obtain ⟨site,injective,reflections⟩ := integer_chart A coord inj rigid
  exact AffineRareHalf.of_rigidity A site injective reflections

/-- Ordinary Cartesian coordinates may be used directly when every equal
distance has the same two squared Cartesian coordinate displacements. -/
theorem cartesian (A : Finset Plane)
    (rigid : ComponentRigidity A (fun z => (z 0,z 1))) :
    A.card/2 ≤ (rareDistances A).card := by
  apply half_card A (fun z => (z 0,z 1)) _ rigid
  intro x _ y _ equal
  ext i
  fin_cases i
  · exact congrArg Prod.fst equal
  · exact congrArg Prod.snd equal

end Erdos132.RealReflectionRarity

#print axioms Erdos132.RealReflectionRarity.integer_chart
#print axioms Erdos132.RealReflectionRarity.half_card
#print axioms Erdos132.RealReflectionRarity.cartesian
