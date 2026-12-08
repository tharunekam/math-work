module

public import HostCubicBase

@[expose] public section

namespace Erdos552.HostCubic

open CubicCycleBoundary

/-- A bijective labeling of the graph by one of the explicitly tabulated models. -/
def IsModel {V : Type} (E : V → V → Prop) (n : Nat) : Prop :=
  ∃ f : Fin n → V, Injective f ∧ (∀ v, ∃ i, f i = v) ∧
    ∀ i j, E (f i) (f j) ↔ edge i.val j.val = true

/-- The adjacency and coverage data on the four core vertices, six boundary
vertices and the optional vertex outside their union. -/
structure LabelledModel {V : Type} (E : V → V → Prop) where
  core : Fin 4 → V
  boundary : Fin 6 → V
  extra : Option V
  core_inj : Injective core
  boundary_inj : Injective boundary
  apart : ∀ i b, core i ≠ boundary b
  extra_core : ∀ v, extra = some v → ∀ i, v ≠ core i
  extra_boundary : ∀ v, extra = some v → ∀ b, v ≠ boundary b
  cover : ∀ v, (∃ i, v = core i) ∨ (∃ b, v = boundary b) ∨ extra = some v
  core_edges : ∀ i j, E (core i) (core j) ↔ j = mate i
  incidence : ∀ i b, E (core i) (boundary b) ↔ incident b i = true
  boundary_edges : ∀ a b, E (boundary a) (boundary b) ↔ entry (cycleRow a) b = true
  extra_core_edges : ∀ v, extra = some v → ∀ i, ¬ E v (core i)
  extra_boundary_edges : ∀ v, extra = some v → ∀ b, E v (boundary b) ↔ b.val < 2

end Erdos552.HostCubic
