import RamseyHighRatioShortfall
import ErdosCellFirstMoment

namespace Erdos77Overlap

open Finset SimpleGraph

/-- A red-blue common neighborhood cannot contain a monochromatic
k-clique inside any diagonal (k+1)-avoider. -/
theorem opposite_ramsey_cap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) (u v : V) :
    mixedCount G u v≤diagonalRamsey k-1 := by
  classical
  let S := G.neighborFinset u ∩ Gᶜ.neighborFinset v
  by_contra! high
  have enough : classicalRamsey k k≤S.card := by
    change diagonalRamsey k≤S.card
    change diagonalRamsey k-1<S.card at high
    omega
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G k k S enough with
    ⟨C,inc,hit⟩ | ⟨C,inc,hit⟩
  · exact red _ (hit.insert (fun x hx => SimpleGraph.mem_neighborFinset.mp (Finset.mem_inter.mp (inc hx)).1))
  · exact blue _ (hit.insert (fun x hx => SimpleGraph.mem_neighborFinset.mp (Finset.mem_inter.mp (inc hx)).2))

/-- At every actual diagonal Ramsey scale k≥724 where the critical
order exceeds eight times the mixed Ramsey cap, every critical graph
has a mixed row or column with the indicated large deficit. -/
theorem diagonal_critical_shortfall (k : ℕ) (hk : 724≤k)
    (G : SimpleGraph (Fin (diagonalRamsey (k+1)-1))) [DecidableRel G.Adj]
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1))
    (high : 8*(diagonalRamsey k-1)<diagonalRamsey (k+1)-2) :
    (∃ u,diagonalRamsey (k+1)-1<(diagonalRamsey k-1)+rowShortfall G (diagonalRamsey k-1) u) ∨
    (∃ u,diagonalRamsey (k+1)-1<(diagonalRamsey k-1)+rowShortfall Gᶜ (diagonalRamsey k-1) u) := by
  classical
  have exponential := Erdos77FirstMoment.two_pow_lt_diagonalRamsey ((k-2)/2) (k+1)
    (by omega) (by omega)
  have lower : 2^((k-2)/2)≤Fintype.card (Fin (diagonalRamsey (k+1)-1)) := by
    rw [Fintype.card_fin]
    omega
  have jump : 8*(diagonalRamsey k-1)<Fintype.card (Fin (diagonalRamsey (k+1)-1))-1 := by
    rw [Fintype.card_fin]
    omega
  simpa only [Fintype.card_fin] using high_ratio_shortfall G k (diagonalRamsey k-1) hk lower jump
    (opposite_ramsey_cap G k red blue) red blue

end Erdos77Overlap

#print axioms Erdos77Overlap.opposite_ramsey_cap
#print axioms Erdos77Overlap.diagonal_critical_shortfall
