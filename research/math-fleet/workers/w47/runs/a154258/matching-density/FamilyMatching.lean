module

prelude
public import MatchingCauchy
import Init.RCases

@[expose] public section

namespace A154258.GreedyMatching

def leftDegree (edges : List Edge) (s : Nat) :=
  total (fun e => if e.1 = s then 1 else 0) edges

def rightDegree (edges : List Edge) (t : Nat) :=
  total (fun e => if e.2 = t then 1 else 0) edges

def endpointDegrees (edges : List Edge) : List Edge → List Nat
  | [] => []
  | e :: selected => leftDegree edges e.1 :: rightDegree edges e.2 :: endpointDegrees edges selected

theorem endpointDegrees_length (edges selected : List Edge) :
    (endpointDegrees edges selected).length = 2 * selected.length := by
  induction selected with
  | nil => rfl
  | cons e selected ih => simp only [endpointDegrees, List.length_cons, ih]; omega

theorem endpointDegrees_sum (edges selected : List Edge) :
    total id (endpointDegrees edges selected) =
      total (fun f => total (fun e => incidence e f) edges) selected := by
  induction selected with
  | nil => rfl
  | cons e selected ih =>
    simp only [endpointDegrees, total, id, ih, incidence, total_add, leftDegree, rightDegree]
    omega

def allDegrees : List (List Edge) → List Nat
  | [] => []
  | edges :: family => endpointDegrees edges (greedy edges) ++ allDegrees family

theorem total_append {α : Type} (f : α → Nat) (xs ys : List α) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp only [List.nil_append, total, Nat.zero_add]
  | cons a xs ih => simp only [List.cons_append, total, ih, Nat.add_assoc]

theorem allDegrees_length (family : List (List Edge)) :
    (allDegrees family).length = 2 * total (fun g => (greedy g).length) family := by
  induction family with
  | nil => rfl
  | cons g rest ih => simp only [allDegrees, List.length_append, endpointDegrees_length, ih, total, Nat.mul_add]

theorem edge_sum_le_allDegrees (family : List (List Edge)) :
    total List.length family ≤ total id (allDegrees family) := by
  induction family with
  | nil => exact Nat.le_refl 0
  | cons g rest ih =>
    simp only [total, allDegrees, total_append, endpointDegrees_sum]
    exact Nat.add_le_add (edge_count_le_matched_degrees g) ih

/-- For a family of graphs the square of its total edge count is bounded by
twice the total matching size times the sum of the squared matched-endpoint
degrees. The selected endpoints are pairwise distinct on each side. -/
theorem family_matching_bound (family : List (List Edge)) :
    total List.length family * total List.length family ≤
      2 * total (fun g => (greedy g).length) family *
        total (fun d => d*d) (allDegrees family) := by
  have h := edge_sum_le_allDegrees family
  have cs := list_cauchy (allDegrees family)
  rw [allDegrees_length] at cs
  exact Nat.le_trans (Nat.mul_le_mul h h) cs

end A154258.GreedyMatching

#print axioms A154258.GreedyMatching.family_matching_bound
