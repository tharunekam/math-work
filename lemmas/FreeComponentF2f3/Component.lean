import SplitForestReachability

/- Construct a genuine ordinary forest from a closed reachable component.
   Uses the original 788f Reached and OrdinaryForest definitions unchanged.
   Formal adaptation: sess-20261211-2242-f2f3. -/

namespace FreeComponentF2f3

open Erdos1052.SplitForestDyadic
open scoped Classical

/-- The vertices reached from the chosen roots inside the ambient supply list. -/
noncomputable def componentVertices (P R : List Nat) (ch : Nat → List Nat) : List Nat :=
  P.filter (fun q => decide (Reached P R ch q))

theorem componentVertices_mem {P R : List Nat} {ch : Nat → List Nat} {q : Nat} :
    q ∈ componentVertices P R ch ↔ q ∈ P ∧ Reached P R ch q := by
  simp only [componentVertices, List.mem_filter, decide_eq_true_eq]

theorem componentVertices_subset (P R : List Nat) (ch : Nat → List Nat) :
    componentVertices P R ch ⊆ P :=
  fun _ h => (componentVertices_mem.mp h).1

/-- Raw root and child closure suffice to keep every reached point ambient. -/
theorem component_reached_mem {P R : List Nat} {ch : Nat → List Nat}
    (rootsSubset : R ⊆ P)
    (closed : ∀ p ∈ componentVertices P R ch, ∀ q ∈ ch p, q ∈ P)
    {q : Nat} (reach : Reached P R ch q) : q ∈ P := by
  cases reach with
  | root member => exact rootsSubset member
  | next ambient parent edge =>
    exact closed _ (componentVertices_mem.mpr ⟨ambient, parent⟩) _ edge

theorem componentVertices_mem_iff {P R : List Nat} {ch : Nat → List Nat}
    (rootsSubset : R ⊆ P)
    (closed : ∀ p ∈ componentVertices P R ch, ∀ q ∈ ch p, q ∈ P)
    {q : Nat} : q ∈ componentVertices P R ch ↔ Reached P R ch q := by
  rw [componentVertices_mem]
  exact ⟨And.right, fun reach => ⟨component_reached_mem rootsSubset closed reach, reach⟩⟩

theorem componentVertices_nodup {P : List Nat} (R : List Nat) (ch : Nat → List Nat)
    (nd : P.Nodup) : (componentVertices P R ch).Nodup := nd.filter _

/-- The actual supply permutation follows from reachability and the original
incidence list having no repeated occurrence. It is not an input hypothesis. -/
theorem component_supplied {P R : List Nat} {ch : Nat → List Nat}
    (nd : P.Nodup) (rootsSubset : R ⊆ P)
    (closed : ∀ p ∈ componentVertices P R ch, ∀ q ∈ ch p, q ∈ P)
    (incidenceNodup : (R ++ (componentVertices P R ch).flatMap ch).Nodup) :
    (componentVertices P R ch).Perm (R ++ (componentVertices P R ch).flatMap ch) := by
  apply (List.perm_ext_iff_of_nodup (componentVertices_nodup R ch nd) incidenceNodup).mpr
  intro q
  constructor
  · intro member
    have reach := (componentVertices_mem.mp member).2
    cases reach with
    | root root => exact List.mem_append_left _ root
    | next ambient parent edge =>
      exact List.mem_append_right _
        (List.mem_flatMap_of_mem (componentVertices_mem.mpr ⟨ambient, parent⟩) edge)
  · intro supplied
    apply (componentVertices_mem_iff rootsSubset closed).mpr
    rcases List.mem_append.mp supplied with root | child
    · exact .root root
    · obtain ⟨p, member, edge⟩ := List.mem_flatMap.mp child
      obtain ⟨ambient, parent⟩ := componentVertices_mem.mp member
      exact .next ambient parent edge

/-- A free ordinary component with no distinguished-prime multiplicity. -/
noncomputable def component (bin : Nat → Nat) (P R : List Nat) (ch : Nat → List Nat)
    (nd : P.Nodup) (rootsSubset : R ⊆ P)
    (closed : ∀ p ∈ componentVertices P R ch, ∀ q ∈ ch p, q ∈ P)
    (incidenceNodup : (R ++ (componentVertices P R ch).flatMap ch).Nodup)
    (factor : ∀ p ∈ componentVertices P R ch, p + 1 = 2 ^ bin p * (ch p).prod)
    (positive : ∀ p ∈ componentVertices P R ch, 0 < p)
    (binPositive : ∀ p ∈ componentVertices P R ch, 0 < bin p) :
    OrdinaryForest bin (fun _ => 0) where
  vertices := componentVertices P R ch
  roots := R
  children := ch
  supplied := component_supplied nd rootsSubset closed incidenceNodup
  factor := fun p hp => by simpa only [Nat.pow_zero, Nat.mul_one] using factor p hp
  positive := positive
  evenFactor := binPositive

variable (bin : Nat → Nat) (P R : List Nat) (ch : Nat → List Nat)
  (nd : P.Nodup) (rootsSubset : R ⊆ P)
  (closed : ∀ p ∈ componentVertices P R ch, ∀ q ∈ ch p, q ∈ P)
  (incidenceNodup : (R ++ (componentVertices P R ch).flatMap ch).Nodup)
  (factor : ∀ p ∈ componentVertices P R ch, p + 1 = 2 ^ bin p * (ch p).prod)
  (positive : ∀ p ∈ componentVertices P R ch, 0 < p)
  (binPositive : ∀ p ∈ componentVertices P R ch, 0 < bin p)

theorem component_vertices :
    (component bin P R ch nd rootsSubset closed incidenceNodup factor positive binPositive).vertices =
      componentVertices P R ch := rfl

theorem component_roots :
    (component bin P R ch nd rootsSubset closed incidenceNodup factor positive binPositive).roots = R :=
  rfl

theorem component_children :
    (component bin P R ch nd rootsSubset closed incidenceNodup factor positive binPositive).children = ch :=
  rfl

theorem component_subset :
    (component bin P R ch nd rootsSubset closed incidenceNodup factor positive binPositive).vertices ⊆ P :=
  componentVertices_subset P R ch

theorem component_nodup :
    (component bin P R ch nd rootsSubset closed incidenceNodup factor positive binPositive).vertices.Nodup :=
  componentVertices_nodup R ch nd

theorem component_mem_iff {q : Nat} :
    q ∈ (component bin P R ch nd rootsSubset closed incidenceNodup factor positive binPositive).vertices ↔
      Reached P R ch q :=
  componentVertices_mem_iff rootsSubset closed

theorem component_root_mem {q : Nat} (root : q ∈ R) :
    q ∈ (component bin P R ch nd rootsSubset closed incidenceNodup factor positive binPositive).vertices :=
  (componentVertices_mem_iff rootsSubset closed).mpr (.root root)

theorem component_roots_prod :
    (component bin P R ch nd rootsSubset closed incidenceNodup factor positive binPositive).roots.prod =
      R.prod := rfl

end FreeComponentF2f3
