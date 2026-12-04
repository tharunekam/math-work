import C4MixedGainCounting
import C4LossOrientationCounting

/-!
# An exact weighted budget for far two-support vertices

A vertex supported on two positive-private roots and avoiding both selected
representatives forces an actual edge between those representatives. Its
exact support excludes both orientations of that edge from the actual loss
relation. C4-freeness bounds the number of such vertices at each edge by one.

Far mixed-support vertices are bounded by the already proved sum of actual
losses. The two families therefore share the actual representative graph
budget with weights two and one. This controls exact two-support vertices;
it does not settle the Erdős 159 root or the zero-private support problem.
-/

namespace Erdos159Research

open SimpleGraph Finset
open scoped BigOperators

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Two positive support roots with both representatives avoided force an edge. -/
theorem far_two_support_representatives_adj [Finite V] {I : Finset V}
    (hI : G.IsMaximumIndepSet I) (p : V → V) {a b q : V}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (hpa : PrivateNeighbor G I a (p a)) (hpb : PrivateNeighbor G I b (p b))
    (hq : SwapReplacement G I a b (p b) q) (havoid : ¬ G.Adj (p a) q) :
    G.Adj (p a) (p b) := by
  classical
  let T : Finset V := {a, b}
  have htrace : ∀ z, z ∈ T ↔ z ∈ I ∧ G.Adj q z := by
    intro z
    constructor
    · intro hz
      have hzpair : z = a ∨ z = b := by
        simpa only [T, Finset.mem_insert, Finset.mem_singleton] using hz
      rcases hzpair with rfl | rfl
      · exact ⟨ha, hq.2.1.symm⟩
      · exact ⟨hb, hq.2.2.1.symm⟩
    · rintro ⟨hz, hqz⟩
      simpa only [T, Finset.mem_insert, Finset.mem_singleton] using
        hq.2.2.2.1 z hz hqz
  have hpT : ∀ z ∈ T, PrivateNeighbor G I z (p z) := by
    intro z hz
    have hzpair : z = a ∨ z = b := by
      simpa only [T, Finset.mem_insert, Finset.mem_singleton] using hz
    rcases hzpair with rfl | rfl
    · exact hpa
    · exact hpb
  have havoidT : ∀ z ∈ T, ¬ G.Adj q (p z) := by
    intro z hz
    have hzpair : z = a ∨ z = b := by
      simpa only [T, Finset.mem_insert, Finset.mem_singleton] using hz
    rcases hzpair with rfl | rfl
    · exact fun h => havoid h.symm
    · exact fun h => hq.2.2.2.2 h.symm
  obtain ⟨c, hc, d, hd, hcd, hedge⟩ := representative_edge_of_avoidance G hI q p
    htrace ⟨a, ha, b, hb, hab, hq.2.1.symm, hq.2.2.1.symm⟩ hpT havoidT
  have hcpair : c = a ∨ c = b := by
    simpa only [T, Finset.mem_insert, Finset.mem_singleton] using hc
  have hdpair : d = a ∨ d = b := by
    simpa only [T, Finset.mem_insert, Finset.mem_singleton] using hd
  rcases hcpair with hca | hcb
  · rcases hdpair with hda | hdb
    · exact (hcd (hca.trans hda.symm)).elim
    · simpa only [hca, hdb] using hedge
  · rcases hdpair with hda | hdb
    · simpa only [hcb, hda] using hedge.symm
    · exact (hcd (hcb.trans hdb.symm)).elim

/-- An exact outside trace on an unordered positive-root pair, avoiding both representatives. -/
def FarPairWitness (I : Finset V) (p : V → V)
    (e : Sym2 (positivePrivateRoots G I)) (q : V) : Prop :=
  q ∉ I ∧
    (∀ z ∈ I, G.Adj q z ↔ ∃ a ∈ e, (a : V) = z) ∧
    ∀ a ∈ e, ¬ G.Adj (p (a : V)) q

/--
Far positive two-support vertices use two edge orientations each, while far
mixed vertices use the remaining actual loss budget of the same graph.
-/
theorem far_two_support_weighted_bound [Fintype V] [DecidableRel G.Adj]
    (hc4 : CommonNeighborUnique G) {I A M : Finset V}
    (hI : IsPrivateOptimalMaximum G I) (p : V → V)
    (hp : ∀ v ∈ positivePrivateRoots G I, PrivateNeighbor G I v (p v))
    (hA : ∀ q ∈ A, ∃ a ∈ positivePrivateRoots G I,
      ∃ b ∈ positivePrivateRoots G I, a ≠ b ∧
        SwapReplacement G I a b (p b) q ∧ ¬ G.Adj (p a) q)
    (hM : ∀ q ∈ M, ∃ v ∈ positivePrivateRoots G I, ∃ u ∈ I,
      u ∉ positivePrivateRoots G I ∧ SwapReplacement G I u v (p v) q) :
    2 * A.card + M.card ≤
      2 * (representativeGraph G (positivePrivateRoots G I) p).edgeFinset.card := by
  classical
  let J := positivePrivateRoots G I
  let H := representativeGraph G J p
  let rootPair : Sym2 J → Finset V :=
    fun e => (Sym2.map (fun a : J => (a : V)) e).toFinset
  let F : Finset (Sym2 J) :=
    H.edgeFinset.filter (fun e => ∃ q ∈ A, FarPairWitness G I p e q)
  have hF : F ⊆ H.edgeFinset := by
    intro e he
    exact (Finset.mem_filter.mp he).1
  have hpairBound : ∀ e : Sym2 J, e ∈ H.edgeFinset →
      (commonFinset G (rootPair e)).card ≤ 1 := by
    intro e
    refine Sym2.inductionOn e ?_
    intro a b hedge
    have hadj : G.Adj (p (a : V)) (p (b : V)) :=
      SimpleGraph.mem_edgeFinset.mp hedge
    have hab : (a : V) ≠ (b : V) := fun heq => hadj.ne (congrArg p heq)
    apply commonFinset_card_le_one G hc4
    simp only [rootPair, Sym2.map_mk, Sym2.toFinset_mk_eq]
    simp [hab]
  have hcover : A ⊆ F.biUnion (fun e => commonFinset G (rootPair e)) := by
    intro q hqA
    obtain ⟨a, ha, b, hb, hab, hreplacement, havoidA⟩ := hA q hqA
    have haI : a ∈ I := ((mem_positivePrivateRoots G).mp ha).1
    have hbI : b ∈ I := ((mem_positivePrivateRoots G).mp hb).1
    have hadj : G.Adj (p a) (p b) := far_two_support_representatives_adj G hI.1 p
      haI hbI hab (hp a ha) (hp b hb) hreplacement havoidA
    let a' : J := ⟨a, ha⟩
    let b' : J := ⟨b, hb⟩
    have hwitness : FarPairWitness G I p s(a', b') q := by
      refine ⟨hreplacement.1, ?_, ?_⟩
      · intro z hz
        constructor
        · intro hqz
          rcases hreplacement.2.2.2.1 z hz hqz with hza | hzb
          · exact ⟨a', Sym2.mem_iff.mpr (Or.inl rfl), hza.symm⟩
          · exact ⟨b', Sym2.mem_iff.mpr (Or.inr rfl), hzb.symm⟩
        · rintro ⟨c, hc, hcz⟩
          rcases Sym2.mem_iff.mp hc with rfl | rfl
          · rw [← hcz]
            exact hreplacement.2.1.symm
          · rw [← hcz]
            exact hreplacement.2.2.1.symm
      · intro c hc
        rcases Sym2.mem_iff.mp hc with rfl | rfl
        · exact havoidA
        · exact hreplacement.2.2.2.2
    apply Finset.mem_biUnion.mpr
    refine ⟨s(a', b'), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨?_, q, hqA, hwitness⟩
      exact SimpleGraph.mem_edgeFinset.mpr (show H.Adj a' b' from hadj)
    · simp only [rootPair, Sym2.map_mk, Sym2.toFinset_mk_eq]
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzSingleton
      · exact hreplacement.2.1.symm
      · rcases Finset.mem_singleton.mp hzSingleton with rfl
        exact hreplacement.2.2.1.symm
  have hAcount : A.card ≤ F.card := by
    apply (Finset.card_le_card hcover).trans
    simpa only [Nat.mul_one] using
      (Finset.card_biUnion_le_card_mul F (fun e => commonFinset G (rootPair e)) 1
        (fun e he => hpairBound e (hF he)))
  have havoid : ∀ a b : positivePrivateRoots G I,
      (b : V) ∈ privateSwapLosses G I (a : V) (p (a : V)) → s(a, b) ∉ F := by
    intro a b hloss heF
    obtain ⟨q, _hqA, hwitness⟩ := (Finset.mem_filter.mp heF).2
    have hadj : G.Adj (p (a : V)) (p (b : V)) :=
      SimpleGraph.mem_edgeFinset.mp (hF heF)
    have hab : (a : V) ≠ (b : V) := fun heq => hadj.ne (congrArg p heq)
    have haI : (a : V) ∈ I := ((mem_positivePrivateRoots G).mp a.property).1
    have hbI : (b : V) ∈ I := ((mem_positivePrivateRoots G).mp b.property).1
    have haPair : a ∈ s(a, b) := Sym2.mem_iff.mpr (Or.inl rfl)
    have hbPair : b ∈ s(a, b) := Sym2.mem_iff.mpr (Or.inr rfl)
    have hqa : G.Adj q (a : V) :=
      (hwitness.2.1 (a : V) haI).mpr ⟨a, haPair, rfl⟩
    have hqb : G.Adj q (b : V) :=
      (hwitness.2.1 (b : V) hbI).mpr ⟨b, hbPair, rfl⟩
    have hsupport : ∀ z ∈ I, G.Adj q z → z = (a : V) ∨ z = (b : V) := by
      intro z hz hqz
      obtain ⟨c, hc, hcz⟩ := (hwitness.2.1 z hz).mp hqz
      rcases Sym2.mem_iff.mp hc with hca | hcb
      · exact Or.inl (hcz.symm.trans (congrArg (fun t : J => (t : V)) hca))
      · exact Or.inr (hcz.symm.trans (congrArg (fun t : J => (t : V)) hcb))
    have hexclude := two_support_excludes_both_losses G hI.1.isIndepSet
      haI hbI hab (hp (a : V) a.property) (hp (b : V) b.property)
      hwitness.1 hqa.symm hqb.symm hsupport
      (hwitness.2.2 a haPair) (hwitness.2.2 b hbPair)
    exact hexclude.1 hloss
  have hbudget := private_loss_oriented_budget G hc4 hI.1.isIndepSet p hp hF havoid
  have hMcount := mixed_replacement_card_le_losses G hc4 hI p hp hM
  omega

end Erdos159Research
