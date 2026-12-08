import RamseyUniversalityGraph
import ErdosCellFirstMoment

namespace Erdos77Universality

open SimpleGraph

/-- Every maximum-order (k,k)-avoiding graph, for every k≥16384, packs
ceil((R(k)-1)/34) vertex-disjoint induced copies of arbitrarily and separately
prescribed 17-vertex graphs. The finite order bound is the classical Erdős
first-moment lower bound, proved in the checked ErdosCellFirstMoment specialization. -/
theorem critical_graph_universality (k : ℕ) (hk : 16384≤k)
    (G : SimpleGraph (Fin (diagonalRamsey k-1))) (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (H : Fin ((diagonalRamsey k-1+33)/34) → SimpleGraph (Fin 17)) :
    ∃ f : (j : Fin ((diagonalRamsey k-1+33)/34)) → H j ↪g G,
      ∀ j l, j≠l → ∀ u v, f j u≠f l v := by
  have order := Erdos77FirstMoment.two_pow_lt_diagonalRamsey ((k-2)/2) k (by omega) (by omega)
  exact graph_seventeen_packing (diagonalRamsey k-1) k hk G red blue (by omega) H

end Erdos77Universality
#print axioms Erdos77Universality.critical_graph_universality
