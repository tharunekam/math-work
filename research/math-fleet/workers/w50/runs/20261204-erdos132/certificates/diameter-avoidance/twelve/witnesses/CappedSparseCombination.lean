import CappedSparseRows

namespace Erdos132.CappedSparseRows
open Erdos132.FourCoefficient

def scaledTarget (p : Certificate) : Quadratic :=
  qmap (mul (modulus p.chart) p.denominator) (target p.chart p.goal)

def scaledRow (p : Certificate) (a : Nat × V) : Quadratic :=
  qmap (mul (modulus p.chart) a.2) (row p.chart p.observer a.1 (frame p.chart p.observer))

def accumulated (p : Certificate) : Quadratic :=
  p.weights.foldl (fun v a => qzip add v (scaledRow p a)) zero

theorem verify_spec (p : Certificate) (h : verify p = true) :
    p.goal < 4 ∧ Closed (modulus p.chart) p.denominator ∧ p.denominator ≠ constant 0 ∧
    (∀ a ∈ p.weights, a.1 < 13) ∧ scaledTarget p = accumulated p := by
  simpa only [verify,scaledTarget,accumulated,scaledRow,Bool.and_eq_true,decide_eq_true_eq,
    degreeOK_iff,List.all_eq_true,and_assoc] using h

private theorem fold_preserves (p : Certificate) (P : Quadratic → Prop)
    (combine : ∀ u v, P u → P v → P (qzip add u v))
    (xs : List (Nat × V)) (allowed : ∀ a ∈ xs, P (scaledRow p a)) (start : Quadratic)
    (init : P start) : P (xs.foldl (fun v a => qzip add v (scaledRow p a)) start) := by
  induction xs generalizing start with
  | nil => exact init
  | cons h t ih =>
    apply ih (fun a ha => allowed a (List.mem_cons_of_mem _ ha))
    exact combine _ _ init (allowed h (List.mem_cons_self ..))

/-- Any additive homogeneous relation satisfied by all the certified scaled
rows also holds for the scaled target. The recognized degree bound and
nonzero multiplier can be used at once in an irreducible field chart. -/
theorem target_of_rows (p : Certificate) (h : verify p = true) (P : Quadratic → Prop)
    (initial : P zero) (combine : ∀ u v, P u → P v → P (qzip add u v))
    (rows : ∀ i, i < 13 → ∀ a : V, P (scaledRow p (i,a))) : P (scaledTarget p) := by
  obtain ⟨_,_,_,valid,eq⟩ := verify_spec p h
  rw [eq]
  apply fold_preserves p P combine p.weights _ zero initial
  rintro ⟨i,a⟩ ha
  exact rows i (valid (i,a) ha) a

end Erdos132.CappedSparseRows

#print axioms Erdos132.CappedSparseRows.verify_spec
#print axioms Erdos132.CappedSparseRows.target_of_rows
