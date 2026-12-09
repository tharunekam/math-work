prelude
import Support26407SievePathPhysical
import Support26407SievePathMask
import Support26407SievePathOrder
import Support26407SieveFloor
import Support26407ForestGeometry

namespace Support26407SievePath
open Support26407DirectMasks Support26407FactorSupport Support26407ChainStep
open Support26407ChainGeometry Support26407PackingCosts Repeated41TailRows Force8191Euler

/-- Every physical outside path is covered, with no supplied primality
test, floor estimate, multiplier membership, or per-edge search check. -/
theorem covered_actual (arm : Arm) {V : List Nat} (laws : Laws V (known arm V) (outside arm V))
    (base : anchors arm ⊆ V)
    (ordinary : ∀ t ∈ V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    (simple : ∀ p ∈ V, ∀ t ∈ V, ¬ t*t ∣ p+1)
    {u v : Nat} (hu : 0 < u) (hv : 0 < v)
    (balance : (u+1)*(v+1)*eulerNum V = 2*u*v*V.prod)
    (d : Nat) {q : Nat} {tail : List Nat} (inside : q::tail ⊆ outside arm V)
    (steps : SupplierSteps q tail) :
    Covered (search arm V) d (root (search arm V) (known arm V) q) tail := by
  have pos : ∀ p ∈ V, 0 < p := fun p hp =>
    Nat.lt_of_lt_of_le (by decide : 0 < 2) (ordinary p hp).1.1
  exact covered arm laws base
    (fun _ hp => Support26407SieveFloor.actual_large arm base hu hv pos laws.child balance hp)
    ordinary simple hu hv balance d inside steps

/-- A physical chain starting at an actual leaf is bounded by the recursive
reference price with its sorted distinct multipliers, reduced Euler ratio,
and bits computed from the selected squarefree product. -/
theorem reference_leaf (arm : Arm) {V : List Nat} (laws : Laws V (known arm V) (outside arm V))
    (base : anchors arm ⊆ V)
    (ordinary : ∀ t ∈ V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    (simple : ∀ p ∈ V, ∀ t ∈ V, ¬ t*t ∣ p+1)
    {u v : Nat} (hu : 0 < u) (hv : 0 < v)
    (balance : (u+1)*(v+1)*eulerNum V = 2*u*v*V.prod)
    (d : Nat) {q : Nat} {tail : List Nat} (inside : q::tail ⊆ outside arm V)
    (steps : SupplierSteps q tail) (leaf : ∀ t ∈ outside arm V, ¬ t ∣ q+1)
    {rn rd g : Nat} (hg : 0 < g) (hn : eulerNum (known arm V) = rn*g) (hd : (known arm V).prod = rd*g) :
    let c := search arm V
    let t := (Support26407FactorForms.selected c.anchors (q+1)).prod
    mass (cost (outside arm V)) (q::tail) ≤ price (sortedSearch c) d
      (referenceRoot c rn rd q t) * denominator (outside arm V) := by
  dsimp only
  obtain ⟨a,b,_,form⟩ := Support26407FactorForms.leaf_form laws ordinary simple
    (inside (List.mem_cons_self ..)) leaf
  have big := (ordinary q (outside_mem laws (inside (List.mem_cons_self ..)))).1.1
  have h := price_sound (search arm V) d (outside arm V) (s:=root (search arm V) (known arm V) q) big inside (covered_actual arm laws base ordinary simple hu hv balance d inside steps)
  rw [price_reference _ d _ q rn rd g hg hn hd form] at h
  rw [price_sorted]
  exact h

/-- The same price bounds every member of the physical forest, whether
anchor-free or labelled. Its leaf, inside vertices and supplier steps are
extracted from the forest partition itself. -/
theorem reference_chain (arm : Arm) {V : List Nat} (laws : Laws V (known arm V) (outside arm V))
    (base : anchors arm ⊆ V)
    (ordinary : ∀ t ∈ V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    (simple : ∀ p ∈ V, ∀ t ∈ V, ¬ t*t ∣ p+1)
    {u v : Nat} (hu : 0 < u) (hv : 0 < v)
    (balance : (u+1)*(v+1)*eulerNum V = 2*u*v*V.prod)
    {free : List (List Nat)} {paid : List (Nat × List Nat)}
    (forest : Support26407ForestPhysical.PhysicalChains (outside arm V) (search arm V).anchors free paid)
    (d : Nat) {q : Nat} {tail : List Nat}
    (member : q::tail ∈ free ∨ ∃ s, (s,q::tail) ∈ paid)
    {rn rd g : Nat} (hg : 0 < g) (hn : eulerNum (known arm V) = rn*g) (hd : (known arm V).prod = rd*g) :
    let c := search arm V
    let t := (Support26407FactorForms.selected c.anchors (q+1)).prod
    mass (cost (outside arm V)) (q::tail) ≤ price (sortedSearch c) d
      (referenceRoot c rn rd q t) * denominator (outside arm V) := by
  have facts : q::tail ⊆ outside arm V ∧ SupplierSteps q tail ∧ ∀ t ∈ outside arm V, ¬ t ∣ q+1 := by
    rcases member with hm | ⟨s,hm⟩
    · obtain ⟨p,xs,eq,leaf,_,steps⟩ := Support26407ForestGeometry.free_supplier forest hm
      cases eq
      exact ⟨fun _ ht => forest.cover.mem_iff.mpr (List.mem_append_left _
        (List.mem_flatten.mpr ⟨_,hm,ht⟩)),steps,leaf⟩
    · obtain ⟨p,xs,eq,_,leaf,steps⟩ := Support26407ForestGeometry.labelled_supplier forest hm
      cases eq
      exact ⟨fun _ ht => forest.cover.mem_iff.mpr (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_,hm,ht⟩)),steps,leaf⟩
  exact reference_leaf arm laws base ordinary simple hu hv balance d facts.1 facts.2.1 facts.2.2 hg hn hd

#print axioms reference_chain

#print axioms covered_actual
#print axioms reference_leaf
end Support26407SievePath
