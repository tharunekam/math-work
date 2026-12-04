namespace Packing35

open OMA.S_oeis_a214294

def witnessShape (n k : ℕ) : Tile :=
  vCells ((k/4)/(n-2)) ((k/4)%(n-2)) ((k/2)%2) (k%2)

theorem witnessShape_legal {n k : ℕ} (hboard : 17 ≤ n) (hk : k/4/(n-2)+3 ≤ n) :
    witnessShape n k ∈ placements n := by
  have hc : (k/4)%(n-2) < n-2 := Nat.mod_lt _ (by omega)
  exact ⟨_,_,_,_,hk,by omega,by omega,by omega,rfl⟩

theorem witness_lower {n : ℕ} (hboard : 17 ≤ n) (ks : List ℕ)
    (legal : ∀ k ∈ ks, k/4/(n-2)+3 ≤ n)
    (disj : (ks.map (witnessShape n)).Pairwise Disjoint)
    (nodup : (ks.map (witnessShape n)).Nodup) : ks.length ≤ OMA.S_oeis_a214294.a n := by
  let ts := ks.map (witnessShape n)
  have packed : IsPacking n ts.toFinset := by
    constructor
    · intro s hs
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
      exact witnessShape_legal hboard (legal _ hk)
    · exact (List.pairwiseDisjoint_iff_coe_toFinset_pairwise_disjoint (f:=id) nodup).mpr disj
  have bound : BddAbove {k : ℕ | ∃ F : Family, IsPacking n F ∧ F.card = k} := by
    refine ⟨n*n,?_⟩
    rintro k ⟨F,hF,rfl⟩
    have h := area hF
    omega
  have card : ts.toFinset.card = ks.length := by
    simpa [ts] using List.toFinset_card_of_nodup nodup
  exact le_csSup bound ⟨ts.toFinset,packed,card⟩

theorem disproof_of_witness {n : ℕ} (hn : 17 ≤ n) (ks : List ℕ)
    (legal : ∀ k ∈ ks, k/4/(n-2)+3 ≤ n)
    (disj : (ks.map (witnessShape n)).Pairwise Disjoint)
    (nodup : (ks.map (witnessShape n)).Nodup)
    (many : (n^2-12)/5 < ks.length) : ¬ (type_of% @OMA.S_oeis_a214294.main) := by
  intro h
  have lo := witness_lower hn ks legal disj nodup
  rw [h n hn] at lo
  omega

end Packing35
