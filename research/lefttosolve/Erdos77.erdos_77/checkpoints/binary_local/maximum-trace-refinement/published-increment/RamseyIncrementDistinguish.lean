import RamseyPublishedIncrement
import RamseyModuleDistinguish
import RamseyCertificate

namespace Erdos77Increment

open SimpleGraph

/-- In an actual larger critical graph, any induced set of old critical
order attaining both old clique caps has at least k+l distinguishing
outside vertices. The theorem is conditional only on that subset existing. -/
theorem critical_copy_distinguishers {V : Type*} [Fintype V] (G : SimpleGraph V)
    (M : Finset V) (k l : ℕ) (hk : 5≤k) (hl : 5≤l)
    (critical : classicalRamsey (k+1) (l+1)≤Fintype.card V+1)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (l+1))
    (oldSize : M.card+1=classicalRamsey k l)
    (oldRed : (G.induce (M : Set V)).cliqueNum=k-1)
    (oldBlue : (G.induce (M : Set V))ᶜ.cliqueNum=l-1) :
    k+l≤(Erdos77Modules.distinguishers G M).card := by
  have external := (Erdos77Modules.every_subset_deficits G M critical red blue).2
  dsimp only at external
  rw [oldRed,oldBlue,show k+1-(k-1)=2 by omega,show l+1-(l-1)=2 by omega] at external
  have rsmall := Erdos77Certificate.classicalRamsey_two_le (l+1)
  have bsmall := Erdos77Certificate.classicalRamsey_two_le (k+1)
  have gain := published_increment k l hk hl
  omega

end Erdos77Increment

#print axioms Erdos77Increment.critical_copy_distinguishers
