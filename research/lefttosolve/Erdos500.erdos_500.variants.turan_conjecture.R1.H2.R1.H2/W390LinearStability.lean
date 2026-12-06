import W390LinearRepair

namespace W390LinearRepair

open W390

/-- Each original one-edge quartet containing a new triple is determined by a pair of that triple. -/
theorem added_star_capacity {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (lin : Linear G)
    (t : Finset (Fin n)) (ht : t.card = 3) (outside : t ∉ G) :
    (star t ∩ singleFour G).card ≤ 3 := by
  classical
  let C := star t ∩ singleFour G
  have witness (Q : ↥C) : ∃ e ∈ G, (e ∩ t).card = 2 ∧ e ∪ t = Q.val := by
    obtain ⟨hs, hbad⟩ := Finset.mem_inter.mp Q.property
    have sub : t ⊆ Q.val := (Finset.mem_filter.mp hs).2
    obtain ⟨hq, hone⟩ := mem_singleFour.mp hbad
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (G.hypergraphInduce Q.val).card by omega)
    obtain ⟨hg, esub⟩ := Finset.mem_filter.mp he
    have he3 := (Finset.mem_powersetCard.mp (hG hg)).2
    have neq : e ≠ t := fun eq => outside (eq ▸ hg)
    have unionSub : e ∪ t ⊆ Q.val := by
      intro x hx
      exact (Finset.mem_union.mp hx).elim (fun h => esub h) (fun h => sub h)
    have unionEq : e ∪ t = Q.val := by
      apply Finset.eq_of_subset_of_card_le unionSub
      by_contra! small
      have eSub : e ⊆ e ∪ t := fun _ hx => Finset.mem_union_left _ hx
      have eqE := Finset.eq_of_subset_of_card_le eSub (by omega)
      have subE : t ⊆ e := by
        intro x hx
        rw [eqE]
        exact Finset.mem_union_right _ hx
      exact neq (Finset.eq_of_subset_of_card_le subE (by omega)).symm
    have sum := Finset.card_union_add_card_inter e t
    rw [unionEq, hq, he3, ht] at sum
    exact ⟨e, hg, by omega, unionEq⟩
  choose e hg hp hu using witness
  let f : ↥C → ↥(t.powersetCard 2) := fun Q =>
    ⟨e Q ∩ t, Finset.mem_powersetCard.mpr
      ⟨fun _ hx => (Finset.mem_inter.mp hx).2, hp Q⟩⟩
  have injective : Function.Injective f := by
    intro Q R same
    have samePair : e Q ∩ t = e R ∩ t :=
      congrArg (fun p : ↥(t.powersetCard 2) => p.val) same
    have edges : e Q = e R := by
      by_contra ne
      have small := lin (e Q) (hg Q) (e R) (hg R) ne
      have subPair : e Q ∩ t ⊆ e Q ∩ e R := by
        intro x hx
        have hx' : x ∈ e R ∩ t := samePair ▸ hx
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx').1⟩
      have bound := Finset.card_le_card subPair
      rw [hp Q] at bound
      omega
    exact Subtype.ext ((hu Q).symm.trans
      ((congrArg (fun u : Finset (Fin n) => u ∪ t) edges).trans (hu R)))
  have bound : C.card ≤ (t.powersetCard 2).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f injective
  rw [Finset.card_powersetCard, ht] at bound
  exact bound

/-- Each quartet containing a retained edge requires an addition, and an added
edge can cover at most three such quartets. -/
theorem retained_edge_stability {n : ℕ} (G H : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (linear : Linear G)
    (hH : H ⊆ Finset.univ.powersetCard 3) (clean : W390Structure.Clean H) :
    (n - 3) * (G ∩ H).card ≤ 3 * (H \ G).card := by
  have hret : G ∩ H ⊆ Finset.univ.powersetCard 3 :=
    fun _ he => hG (Finset.mem_inter.mp he).1
  have linret : Linear (G ∩ H) :=
    fun e he f hf => linear e (Finset.mem_inter.mp he).1 f (Finset.mem_inter.mp hf).1
  have sparse := (linear_iff_quartets G hG).mp linear
  let covers := fun f : Finset (Fin n) => star f ∩ singleFour G
  have covered : singleFour (G ∩ H) ⊆ (H \ G).biUnion covers := by
    intro S hS
    obtain ⟨four, one⟩ := mem_singleFour.mp hS
    have nonempty : 0 < ((G ∩ H).hypergraphInduce S).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp nonempty
    obtain ⟨retained, es⟩ := Finset.mem_filter.mp he
    obtain ⟨eg, eh⟩ := Finset.mem_inter.mp retained
    have ein : e ∈ G.hypergraphInduce S := Finset.mem_filter.mpr ⟨eg, es⟩
    have positive := Finset.card_pos.mpr ⟨e, ein⟩
    have atMost := sparse S four
    have original : S ∈ singleFour G := mem_singleFour.mpr ⟨four, by omega⟩
    obtain ⟨f, hf, sf⟩ := Finset.mem_biUnion.mp (quartet_cover G H clean original)
    rcases Finset.mem_union.mp hf with removed | added
    · obtain ⟨fg, fh⟩ := Finset.mem_sdiff.mp removed
      have fin : f ∈ G.hypergraphInduce S :=
        Finset.mem_filter.mpr ⟨fg, (Finset.mem_filter.mp sf).2⟩
      have eq := Finset.card_le_one.mp atMost e ein f fin
      exact (fh (eq ▸ eh)).elim
    · exact Finset.mem_biUnion.mpr ⟨f, added, Finset.mem_inter.mpr ⟨sf, original⟩⟩
  calc
    (n - 3) * (G ∩ H).card = (G ∩ H).card * (n - 3) := Nat.mul_comm _ _
    _ = (singleFour (G ∩ H)).card := (singleFour_card (G ∩ H) hret linret).symm
    _ ≤ ((H \ G).biUnion covers).card := Finset.card_le_card covered
    _ ≤ ∑ f ∈ H \ G, (covers f).card := Finset.card_biUnion_le
    _ ≤ ∑ _f ∈ H \ G, 3 := by
      apply Finset.sum_le_sum
      intro f hf
      obtain ⟨inH, outG⟩ := Finset.mem_sdiff.mp hf
      exact added_star_capacity G hG linear f (Finset.mem_powersetCard.mp (hH inH)).2 outG
    _ = 3 * (H \ G).card := by simp [Nat.mul_comm]

/-- On at least seven vertices the only minimum-cost clean repair deletes
every input edge. -/
theorem unique_empty_of_optimal {n : ℕ} (hn : 7 ≤ n) (G H : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hH : H ⊆ Finset.univ.powersetCard 3)
    (linear : Linear G) (clean : W390Structure.Clean H) (budget : editCost G H ≤ G.card) :
    H = ∅ := by
  have capacity := retained_edge_stability G H hG linear hH clean
  have lower := Nat.mul_le_mul_right (G ∩ H).card (show 4 ≤ n - 3 by omega)
  have original := Finset.card_sdiff_add_card_inter G H
  have repair := Finset.card_sdiff_add_card_inter H G
  rw [Finset.inter_comm H G] at repair
  change (G \ H).card + (H \ G).card ≤ G.card at budget
  apply Finset.card_eq_zero.mp
  omega

end W390LinearRepair
