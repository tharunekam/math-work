import GraphOrderConstruction
import TruncatedOrdersMathlib
import InfinityOrders

/-! The complete prime interval on ordinary finite simple graphs. -/
namespace Ramsey552.ProjectiveRegularGraphs
open SimpleGraph

theorem consecutive_orders {p n k : Nat} (prime : p.Prime) (two : 2≤k) (even : k%2=0)
    (room : k<p) (low : (k+1)*p≤n) (high : n≤p*p+p+1) :
    ∃ G : SimpleGraph (Fin n), ¬(cycleGraph 4).IsContained G ∧
      ∀ [DecidableRel G.Adj] (v : Fin n), G.degree v=k := by
  have odd : p%2=1 := prime.eq_two_or_odd.resolve_left (by omega)
  exact GraphOrderConstruction.realize
    (InfinityOrders.consecutive_orders (TruncatedOrders.native_prime prime) odd two even room low high)

/-- Any order at which every k-regular graph contains a quadrilateral lies
outside the closed construction interval for every eligible prime. -/
theorem obstruction_location {p n k : Nat} (prime : p.Prime) (two : 2≤k) (even : k%2=0)
    (room : k<p) (force : ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
      (∀ v, F.degree v=k) → (cycleGraph 4).IsContained F) :
    n<(k+1)*p ∨ p*p+p+1<n := by
  classical
  by_contra! inside
  obtain ⟨G,free,reg⟩ := consecutive_orders prime two even room inside.1 inside.2
  exact free (force G (fun v => reg v))

#print axioms consecutive_orders
#print axioms obstruction_location
end Ramsey552.ProjectiveRegularGraphs
