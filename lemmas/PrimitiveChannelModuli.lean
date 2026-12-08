import lemmas.PrimitiveTwoChannelCutoffs

namespace PrimitiveSelector

private theorem basePairwise (k : Nat) : [8, 9, 5^(2*k+1)].Pairwise Nat.Coprime := by
  apply List.pairwise_cons.mpr
  constructor
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · decide
    · exact (by decide : Nat.Coprime 8 5).pow_right _
  · apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      have eq : b = 5^(2*k+1) := by simpa using hb
      subst b
      exact (by decide : Nat.Coprime 9 5).pow_right _
    · simp

private theorem channelPairwise (seed : InertPrime) (start : InertPrimeEdge 3 seed.val) (n : Nat) :
    ((List.range n).map (channelWeight seed start)).Pairwise Nat.Coprime := by
  apply List.pairwise_map.mpr
  apply (@List.nodup_range n).imp
  intro i j different
  exact ((sameChainCoprime seed different).pow_left _).pow_right _

private theorem baseWeightCoprime (seed : InertPrime) (start : InertPrimeEdge 3 seed.val)
    (lo : 7 ≤ seed.val) (k i b : Nat) (hb : b ∈ [8,9,5^(2*k+1)]) :
    b.Coprime (channelWeight seed start i) := by
  obtain ⟨c89,c5⟩ := Nat.coprime_mul_iff_right.mp (chainBaseUnit seed lo i)
  obtain ⟨c8,c9⟩ := Nat.coprime_mul_iff_right.mp c89
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact c8.symm.pow_right _
  · exact c9.symm.pow_right _
  · exact (c5.symm.pow_left _).pow_right _

/-- Pairwise coprimality of the full finite list of CRT moduli, using the
same chosen edge valuations that enter the cutoff bound and the actual rows. -/
theorem channelModuliPairwise (k t u : Nat) :
    ([8,9,5^(2*k+1)] ++ (List.range t).map (channelWeight sevenSeed threeToSeven) ++
      (List.range u).map (channelWeight thirtyOneSeed threeToThirtyOne)).Pairwise Nat.Coprime := by
  let a := (List.range t).map (channelWeight sevenSeed threeToSeven)
  let b := (List.range u).map (channelWeight thirtyOneSeed threeToThirtyOne)
  have both : (a ++ b).Pairwise Nat.Coprime := by
    refine List.pairwise_append.mpr ⟨channelPairwise _ _ _, channelPairwise _ _ _, ?_⟩
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact ((crossChainCoprime i j).pow_left _).pow_right _
  have allRows : ([8,9,5^(2*k+1)] ++ (a ++ b)).Pairwise Nat.Coprime := by
    refine List.pairwise_append.mpr ⟨basePairwise k,both,?_⟩
    intro x hx y hy
    rcases List.mem_append.mp hy with left | right
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp left
      exact baseWeightCoprime sevenSeed threeToSeven (by decide) k i x hx
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp right
      exact baseWeightCoprime thirtyOneSeed threeToThirtyOne (by decide) k j x hx
  exact allRows

end PrimitiveSelector
