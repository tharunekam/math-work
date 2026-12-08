import Support53791TailForestCore
import Support53791TailBridge

namespace Erdos1052.Support53791.Tail.Forest

abbrev Closed := Core.Closed
abbrev UniqueParent := Core.UniqueParent
abbrev Ascends := Core.Ascends

private def liftChain (c : Core.Chain) : Chain := ⟨c.leaf,c.later⟩

/-- The forest decomposition represented in the same chain type used by the
reciprocal estimate. Every selected edge is exposed in leaf-upward order. -/
theorem decompose (vertices : List Nat) (child : Nat → Option Nat)
    (distinct : vertices.Nodup) (closed : Closed vertices child) (unique : UniqueParent vertices child) :
    ∃ cs : List Chain, vertices.Perm (cs.flatMap Chain.vertices) ∧
      ∀ c ∈ cs, child c.leaf = none ∧ Ascends child c.leaf c.later := by
  obtain ⟨cs,perm,valid⟩ := Core.decompose vertices child distinct closed unique
  refine ⟨cs.map liftChain,?_,?_⟩
  · rw [List.flatMap_map]
    exact perm
  · intro c hc
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    exact valid k hk

private theorem chosen_inside {child p xs} (a : Ascends child p xs)
    {q : Nat} (mem : q ∈ xs) : ∃ r, child q = some r := by
  induction xs generalizing p with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with e|h
    · subst q; exact ⟨p,a.1⟩
    · exact ih a.2 h

/-- Boundary vertices are exactly the leaves of the resulting chains. -/
theorem boundary_iff {vertices : List Nat} {cs : List Chain} {child : Nat → Option Nat} (perm : vertices.Perm (cs.flatMap Chain.vertices))
    (ok : ∀ c ∈ cs, child c.leaf = none ∧ Ascends child c.leaf c.later) (q : Nat) :
    (q ∈ vertices ∧ child q = none) ↔ q ∈ cs.map Chain.leaf := by
  constructor
  · rintro ⟨mem,none⟩
    obtain ⟨c,hc,hq⟩ := List.mem_flatMap.mp (perm.mem_iff.mp mem)
    rcases List.mem_cons.mp hq with e|inside
    · exact List.mem_map.mpr ⟨c,hc,e.symm⟩
    · obtain ⟨r,h⟩ := chosen_inside (ok c hc).2 inside
      simp [none] at h
  · intro mem
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    exact ⟨perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨c,hc,by simp [Chain.vertices]⟩),(ok c hc).1⟩

/-- The selected-edge description supplies every raw supplier link required by
the numerical chain estimate. -/
theorem supplier_links {child p ps} (h : Ascends child p ps)
    (raw : ∀ v ∈ p::ps, ∀ w, child v = some w → w < v ∧ w ∣ v+1) :
    SupplierLinks p ps := by
  induction ps generalizing p with
  | nil => trivial
  | cons q qs ih =>
    have r := raw q (by simp) p h.1
    exact ⟨r.1,r.2,ih h.2 (fun v hv => raw v (List.mem_cons_of_mem _ hv))⟩

/-- From the raw selected supplier edges, construct chains suitable for the
arithmetic tail bound at any exact reciprocal denominator. -/
theorem decompose_suppliers (vertices : List Nat) (child : Nat → Option Nat)
    (distinct : vertices.Nodup) (closed : Closed vertices child) (unique : UniqueParent vertices child)
    (divides : ∀ p ∈ vertices, ∀ q, child p = some q → q ∣ p+1)
    (Q : Nat) (charge : Nat → Nat) (range : ∀ p ∈ vertices, C < p)
    (exactCost : ∀ p ∈ vertices, (p-1)*charge p = Q) :
    ∃ cs : List Chain, vertices.Perm (cs.flatMap Chain.vertices) ∧
      (∀ c ∈ cs, child c.leaf = none ∧ Legal Q charge c) ∧
      ∀ q, (q ∈ vertices ∧ child q = none) ↔ q ∈ cs.map Chain.leaf := by
  obtain ⟨cs,perm,ok⟩ := decompose vertices child distinct closed unique
  refine ⟨cs,perm,?_,boundary_iff perm ok⟩
  intro c hc
  have within (q : Nat) (hq : q ∈ c.vertices) : q ∈ vertices :=
    perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨c,hc,hq⟩)
  refine ⟨(ok c hc).1, Legal.of_supplier_links (fun q hq => range q (within q hq))
    (fun q hq => exactCost q (within q hq)) (supplier_links (ok c hc).2 ?_)⟩
  intro p hp q edge
  exact ⟨(closed p (within p hp) q edge).2,divides p (within p hp) q edge⟩

end Erdos1052.Support53791.Tail.Forest
