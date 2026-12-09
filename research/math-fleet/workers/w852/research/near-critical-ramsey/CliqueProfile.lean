import Mathlib.Data.List.Pairwise
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

namespace CliqueProfile

/-- Minimize between retaining a new clique and sacrificing all its edges. -/
def insertClique (b : ℕ) (old : ℕ → ℕ) : ℕ → ℕ
  | 0 => b + old 0
  | k+1 => min (old k) (b + old (k+1))

theorem drop_step (edges : List ℕ) (b k : ℕ) (bounded : ∀ n ∈ edges, n ≤ b) :
    (edges.drop k).sum ≤ b + (edges.drop (k+1)).sum := by
  induction k generalizing edges with
  | zero =>
    cases edges with
    | nil => simp
    | cons a xs =>
      have h := bounded a (by simp)
      simpa using Nat.add_le_add_right h xs.sum
  | succ k ih =>
    cases edges with
    | nil => simp
    | cons a xs =>
      simpa only [List.drop_succ_cons] using
        ih xs (fun n hn => bounded n (List.mem_cons_of_mem _ hn))

/-- The repeated clique recursion on an empty graph saves exactly the
largest k edge counts of the cluster graph, including tied components. -/
theorem sorted_cluster_cost (edges : List ℕ) (ordered : edges.Pairwise (· ≥ ·)) :
    edges.foldr insertClique (fun _ => 0) = fun k => (edges.drop k).sum := by
  induction edges with
  | nil =>
    funext k
    simp
  | cons b xs ih =>
    obtain ⟨largest, tail⟩ := List.pairwise_cons.mp ordered
    rw [List.foldr_cons, ih tail]
    funext k
    cases k with
    | zero => simp [insertClique]
    | succ k =>
      exact min_eq_left (drop_step xs b k largest)

end CliqueProfile

#print axioms CliqueProfile.drop_step
#print axioms CliqueProfile.sorted_cluster_cost
