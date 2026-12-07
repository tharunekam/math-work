import RamseyOverlapGraph
import RamseyTraceRatio

namespace Erdos77Overlap

open SimpleGraph

/-- Convert a uniform one-color degree cap at every diagonal (k+1)-avoider
into a two-sided overlap bound for the actual diagonal Ramsey number. -/
theorem ratio_from_degree (k q : ℕ) (hk : 2≤k) (hq : 2≤q)
    (caps : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n),
      G.CliqueFree (k+1) → Gᶜ.CliqueFree (k+1) → G.degree v ≤ q*(diagonalRamsey k-1)) :
    (q-1)*diagonalRamsey (k+1) ≤ q*q*diagonalRamsey k := by
  classical
  have base := Erdos77Bounds.le_diagonalRamsey k
  have top := Erdos77Bounds.le_diagonalRamsey (k+1)
  obtain ⟨G,red,blue⟩ := Erdos77Bounds.exists_critical_graph (show 0<k+1 by omega)
  let v0 : Fin (diagonalRamsey (k+1)-1) := ⟨0,by omega⟩
  have both := order_of_two_degree_caps G k q hk (by omega) v0 red blue
    (fun v => caps _ G v red blue) (fun v => caps _ Gᶜ v blue (by simpa using red))
  rw [Fintype.card_fin] at both
  exact critical_ratio _ _ q (by omega) (by omega) hq (by simpa only [Nat.sub_sub] using both)

/-- With the original width k/32 at k≥256, the uniform cap 34 gives the
stronger exact rational multiplier 1156/33. -/
theorem diagonal_1156_over_33 {k : ℕ} (big : 256≤k) :
    33*diagonalRamsey (k+1) ≤ 1156*diagonalRamsey k := by
  apply ratio_from_degree k 34 (by omega) (by decide)
  intro n G inst v red blue
  simpa only [SimpleGraph.card_neighborFinset_eq_degree] using Erdos77Traces.degree_cap G big v red blue

end Erdos77Overlap

#print axioms Erdos77Overlap.ratio_from_degree
#print axioms Erdos77Overlap.diagonal_1156_over_33
