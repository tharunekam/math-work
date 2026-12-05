import OutlierDistanceBudget
import SubfieldCuts

namespace Erdos132.SubfieldOutlierBudget

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- For a core whose internal squared distances lie in K, count the sites
seen from one pin at squared distances outside K. Unless those labels are
rare, their remaining multiplicity must be paid by pairs outside the core. -/
theorem pin_budget (A B : Finset Plane) (K : Subfield ℝ) (p : Plane) (hp : p ∈ A)
    (sub : B ⊆ A) (internal : ∀ x ∈ B, ∀ y ∈ B, sqDist x y ∈ K) :
    (A.card+1-2*(A \ B).card) *
        ((B.filter (fun z => sqDist p z ∉ K)).card-2*(rareDistances A).card) ≤
      (A \ B).card*((A \ B).card-1) := by
  classical
  let D := A.offDiag.image (fun xy => dist xy.1 xy.2)
  let L := D.filter (fun d => d^2 ∉ K)
  let E := B.filter (fun z => sqDist p z ∉ K)
  have avoid (d : ℝ) (hd : d ∈ L) (x : Plane) (hx : x ∈ B)
      (y : Plane) (hy : y ∈ B) (eq : dist x y=d) : False := by
    apply (mem_filter.mp hd).2
    rw [←eq]
    exact internal x hx y hy
  have pins (d : ℝ) (hd : d ∈ L) (x : Plane) :
      (B.filter (fun y => dist x y=d)).card≤2 := by
    apply le_trans _ (SubfieldCuts.external_circle_le_two K B x (d^2) (mem_filter.mp hd).2 internal)
    apply card_le_card
    intro y hy
    obtain ⟨yb,eq⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨yb,congrArg (fun z : ℝ => z^2) eq⟩
  have spend := OutlierDistanceBudget.outlier_budget A B L 2 (filter_subset _ _) avoid
    (fun d hd x _ => pins d hd x)
  have inc : E.image (fun z => sqDist p z) ⊆ L.image (fun d => d^2) := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨zb,ne⟩ := mem_filter.mp hz
    have pz : p≠z := by
      intro eq
      exact ne (by simp [eq,sqDist,K.zero_mem])
    have hd : dist p z ∈ D := mem_image.mpr ⟨(p,z),mem_offDiag.mpr ⟨hp,sub zb,pz⟩,rfl⟩
    exact mem_image.mpr ⟨dist p z,mem_filter.mpr ⟨hd,ne⟩,rfl⟩
  have cardD : (E.image (fun z => sqDist p z)).card≤L.card :=
    (card_le_card inc).trans card_image_le
  have count : E.card≤2*L.card := by
    have h : E.card≤(E.image (fun z => sqDist p z)).card*2 :=
      SubfieldCuts.external_pin_count K B p internal
    omega
  have short : E.card-2*(rareDistances A).card≤2*(L.card-(rareDistances A).card) := by omega
  calc
    (A.card+1-2*(A \ B).card)*(E.card-2*(rareDistances A).card) ≤
      (A.card+1-2*(A \ B).card)*(2*(L.card-(rareDistances A).card)) :=
      Nat.mul_le_mul_left _ short
    _ = 2*(A.card+1-2*(A \ B).card)*(L.card-(rareDistances A).card) := by ac_rfl
    _ ≤ _ := spend

end Erdos132.SubfieldOutlierBudget

#print axioms Erdos132.SubfieldOutlierBudget.pin_budget
