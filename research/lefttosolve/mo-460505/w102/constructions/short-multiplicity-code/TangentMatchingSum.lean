prelude
import Init.Omega

namespace TangentMatchingSum

def total {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | p::ps => f p + total f ps

theorem sum_type_bounds {α : Type} (planes : List α) (weight component matching : α → Int)
    (bound : ∀ p, p ∈ planes → 2244 * weight p ≤ 46032 + component p + matching p) :
    2244 * total weight planes ≤ 46032 * (planes.length : Int) +
      total component planes + total matching planes := by
  induction planes with
  | nil => simp [total]
  | cons p ps ih =>
    have h : 2244 * weight p ≤ 46032 + component p + matching p := bound p (List.Mem.head ps)
    have tail := ih (fun q hq => bound q (List.Mem.tail p hq))
    simp only [total, List.length_cons, Int.natCast_succ]
    omega

/-- The ordinary all-plane sum: the component deficit and every positively weighted
endpoint matching cutoff have nonpositive totals. -/
theorem all_plane_bound {α : Type} (planes : List α) (weight component matching : α → Int)
    (n : planes.length=72) (s : Int) (incidence : total weight planes=3*s)
    (component_count : total component planes≤0) (matching_count : total matching planes≤0)
    (per_plane : ∀ p, p ∈ planes → 2244 * weight p ≤ 46032 + component p + matching p) :
    s≤492 := by
  have h := sum_type_bounds planes weight component matching per_plane
  rw [n,incidence] at h
  omega

end TangentMatchingSum
