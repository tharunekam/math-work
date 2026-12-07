import ConcatenateRayPaths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace OrdinalRay

open SimpleGraph

/-- Lifting a ray of distinct rows only requires a within-row connection
between its incoming and outgoing endpoints. The connecting finite paths
may have unbounded lengths. -/
theorem hasRay_of_linked_rows {I V : Type} (G : SimpleGraph (I ×ₗ V))
    (row : ℕ → I) (inj : Function.Injective row) (enter leave : ℕ → V)
    (connected : ∀ n, (G.comap (fun x : V => toLex (row n,x))).Reachable (enter n) (leave n))
    (cross : ∀ n, G.Adj (toLex (row n,leave n)) (toLex (row (n+1),enter (n+1)))) :
    HasRay G := by
  classical
  let P (n : ℕ) := (connected n).some.toPath
  let w (n : ℕ) : (G.comap (fun x : V => toLex (row n,x))).Walk (enter n) (leave n) := (P n).val
  apply hasRay_of_path_segments G (fun n => (w n).length)
    (fun n k => toLex (row n,(w n).getVert k))
  · intro i j a b ha hb eq
    have ij : i = j := inj (congrArg (fun v : I ×ₗ V => (ofLex v).1) eq)
    subst j
    exact ⟨rfl,(P i).property.getVert_injOn ha hb
      (congrArg (fun v : I ×ₗ V => (ofLex v).2) eq)⟩
  · intro n k hk
    exact (w n).adj_getVert_succ hk
  · intro n
    simpa only [Walk.getVert_length,Walk.getVert_zero] using cross n

end OrdinalRay

#print axioms OrdinalRay.hasRay_of_linked_rows
