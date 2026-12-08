prelude
import Extended53Routes

/-! Type and axiom audit for the successor-route certificates. -/
open Level18RouteCriterion
example : Extended53Routes.rows.all valid = true := Extended53Routes.certified
example {E P : Nat → Prop} (rules : Rules E P)
    (ordinary : ∀ w ∈ Extended53Routes.rows, ∀ x ∈ localVertices w, E x)
    (w : Row) (hw : w ∈ Extended53Routes.rows) : ¬ P w.seed :=
  Extended53Routes.excludes rules ordinary w hw
#print axioms Level18RouteCriterion.forbids_seed
#print axioms Extended53Routes.certified
#print axioms Extended53Routes.excludes
