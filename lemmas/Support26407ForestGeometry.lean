prelude
import Support26407ForestPhysical
import Support26407ChainGeometry

/-! Transport the physical accounting paths to the geometry bounds. -/
namespace Support26407ForestGeometry
open Support26407ForestPhysical Support26407ChainGeometry Support26407ForestAnchors

theorem supplierPath_iff (q : Nat) (later : List Nat) : SupplierPath q later ↔ SupplierSteps q later := by
  induction later generalizing q with
  | nil => rfl
  | cons p ps ih => exact and_congr_right (fun _ => ih p)

theorem free_supplier {outside anchors : List Nat} {free : List (List Nat)} {paid : List (Nat × List Nat)}
    (partition : PhysicalChains outside anchors free paid) {c : List Nat} (hc : c ∈ free) :
    ∃ q later, c = q :: later ∧ (∀ t ∈ outside, ¬ t ∣ q+1) ∧
      (∀ t ∈ anchors, ¬ t ∣ q+1) ∧ SupplierSteps q later := by
  obtain ⟨q, later, shape, terminal, unused, path⟩ := partition.freePaths c hc
  exact ⟨q, later, shape, terminal, unused, (supplierPath_iff q later).mp path⟩

theorem labelled_supplier {outside anchors : List Nat} {free : List (List Nat)} {paid : List (Nat × List Nat)}
    (partition : PhysicalChains outside anchors free paid) {pair : Nat × List Nat} (hp : pair ∈ paid) :
    ∃ q later, pair.2 = q :: later ∧ pair.1 = mask anchors q ∧
      (∀ t ∈ outside, ¬ t ∣ q+1) ∧ SupplierSteps q later := by
  obtain ⟨q, later, shape, label, terminal, path⟩ := partition.labelledPaths pair hp
  exact ⟨q, later, shape, label, terminal, (supplierPath_iff q later).mp path⟩

#print axioms supplierPath_iff
#print axioms free_supplier
#print axioms labelled_supplier
end Support26407ForestGeometry
