import RamseyIncrementDistinguish

namespace Erdos77Increment

open SimpleGraph Finset

private theorem cliqueNum_lt_of_free {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (free : G.CliqueFree k) : G.cliqueNum<k := by
  by_contra! high
  obtain ⟨C,hit⟩ := G.exists_isNClique_cliqueNum
  exact (SimpleGraph.CliqueFree.mono high free) C hit

/-- A critical copy attains each of the two predecessor clique bounds,
independently of whether its outside adjacency is homogeneous. -/
theorem exact_critical_cliqueNums {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k l : ℕ) (hk : 2≤k) (hl : 2≤l) (sz : Fintype.card V+1=classicalRamsey k l)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree l) :
    G.cliqueNum=k-1 ∧ Gᶜ.cliqueNum=l-1 := by
  classical
  have stepR := RamseyIncrement.ramseyNumber_strictMono_left (k:=k-1) (s:=l) (by omega) hl
  have stepB := RamseyIncrement.ramseyNumber_strictMono_right (k:=k) (s:=l-1) hk (by omega)
  simp only [donor_eq_classical,show k-1+1=k by omega] at stepR
  simp only [donor_eq_classical,show l-1+1=l by omega] at stepB
  have prevR : classicalRamsey (k-1) l≤(univ : Finset V).card := by
    rw [Finset.card_univ]
    omega
  have prevB : classicalRamsey k (l-1)≤(univ : Finset V).card := by
    rw [Finset.card_univ]
    omega
  have rhi := cliqueNum_lt_of_free G _ red
  have bhi := cliqueNum_lt_of_free Gᶜ _ blue
  constructor
  · rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G (k-1) l univ prevR with
      ⟨C,_,hit⟩|⟨C,_,hit⟩
    · have low := hit.isClique.card_le_cliqueNum
      have num := hit.card_eq
      omega
    · exact (blue C hit).elim
  · rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G k (l-1) univ prevB with
      ⟨C,_,hit⟩|⟨C,_,hit⟩
    · exact (red C hit).elim
    · have low := hit.isClique.card_le_cliqueNum
      have num := hit.card_eq
      omega

/-- The actual induced old avoidance and extremal order imply the mixed
outside bound; saturation is now a derived fact. -/
theorem induced_old_critical_distinguishers {V : Type*} [Fintype V] (G : SimpleGraph V)
    (M : Finset V) (k l : ℕ) (hk : 5≤k) (hl : 5≤l)
    (critical : classicalRamsey (k+1) (l+1)≤Fintype.card V+1)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (l+1))
    (oldSize : M.card+1=classicalRamsey k l)
    (oldR : (G.induce (M : Set V)).CliqueFree k) (oldB : (G.induce (M : Set V))ᶜ.CliqueFree l) :
    k+l≤(Erdos77Modules.distinguishers G M).card := by
  classical
  have size : Fintype.card (M : Set V)+1=classicalRamsey k l := by simpa using oldSize
  obtain ⟨r,b⟩ := exact_critical_cliqueNums (G.induce (M : Set V)) k l
    (by omega) (by omega) size oldR oldB
  exact critical_copy_distinguishers G M k l hk hl critical red blue oldSize r b

end Erdos77Increment

#print axioms Erdos77Increment.exact_critical_cliqueNums
#print axioms Erdos77Increment.induced_old_critical_distinguishers
