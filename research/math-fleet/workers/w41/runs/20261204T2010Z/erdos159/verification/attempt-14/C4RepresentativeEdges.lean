import C4PrivateChargeCounting
import C4EdgeBound

/-!
# The actual graph on selected private representatives

The graph on the finite root subtype has an edge precisely when the selected
representatives are adjacent. Its actual unordered edge count agrees with the
literal root-pair count used by the charging argument. Injectivity of private
representatives transfers common-neighbor uniqueness to this graph.
-/

namespace Erdos159Research

open SimpleGraph Finset

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- The graph on roots whose adjacency is tested on the chosen representatives. -/
abbrev representativeGraph (J : Finset V) (p : V → V) : SimpleGraph J :=
  G.comap (fun v : J => p (v : V))

/-- Membership in the classical pair family, independent of supplied decision instances. -/
@[simp] theorem mem_representativeEdgePairs {J A : Finset V} {p : V → V} :
    A ∈ representativeEdgePairs G J p ↔
      A ∈ J.powersetCard 2 ∧
        ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.Adj (p u) (p v) := by
  classical
  simp only [representativeEdgePairs, Finset.mem_filter]

/-- The literal two-root subsets count actual unordered graph edges exactly. -/
theorem representativeEdgePairs_card_eq [DecidableEq V] [DecidableRel G.Adj]
    (J : Finset V) (p : V → V) :
    (representativeEdgePairs G J p).card = (representativeGraph G J p).edgeFinset.card := by
  classical
  let H := representativeGraph G J p
  let rootPair : Sym2 J → Finset V :=
    fun e => (Sym2.map (fun v : J => (v : V)) e).toFinset
  have hinj : Function.Injective rootPair := by
    intro e f hef
    apply Sym2.map.injective
      (Subtype.val_injective : Function.Injective (fun v : J => (v : V)))
    apply Sym2.ext
    intro v
    have hmem : v ∈ rootPair e ↔ v ∈ rootPair f := by rw [hef]
    simpa only [rootPair, Sym2.mem_toFinset] using hmem
  have himage : H.edgeFinset.image rootPair = representativeEdgePairs G J p := by
    ext A
    constructor
    · intro hA
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hA
      revert he
      refine Sym2.inductionOn e ?_
      intro a b hab
      have hadj : G.Adj (p (a : V)) (p (b : V)) := by
        exact SimpleGraph.mem_edgeFinset.mp hab
      have habroot : (a : V) ≠ (b : V) := by
        intro heq
        exact hadj.ne (congrArg p heq)
      have hrootPair : rootPair s(a, b) = ({(a : V), (b : V)} : Finset V) := by
        simp only [rootPair, Sym2.map_mk, Sym2.toFinset_mk_eq]
      rw [hrootPair]
      apply (mem_representativeEdgePairs G).mpr
      constructor
      · apply Finset.mem_powersetCard.mpr
        constructor
        · intro x hx
          rcases Finset.mem_insert.mp hx with hxa | hxb
          · rw [hxa]
            exact a.property
          · have hxb' : x = (b : V) := Finset.mem_singleton.mp hxb
            rw [hxb']
            exact b.property
        · simp [habroot]
      · exact ⟨(a : V), by simp, (b : V), by simp, habroot, hadj⟩
    · intro hA
      obtain ⟨hApair, a, ha, b, hb, hab, hadj⟩ :=
        (mem_representativeEdgePairs G).mp hA
      obtain ⟨hAJ, hAcard⟩ := Finset.mem_powersetCard.mp hApair
      have hpairsub : ({a, b} : Finset V) ⊆ A := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hxb
        · rw [hxa]
          exact ha
        · have hxb' : x = b := Finset.mem_singleton.mp hxb
          rw [hxb']
          exact hb
      have hpaircard : ({a, b} : Finset V).card = 2 := by simp [hab]
      have hApair : A = {a, b} :=
        (Finset.eq_of_subset_of_card_le hpairsub (by omega)).symm
      let a' : J := ⟨a, hAJ ha⟩
      let b' : J := ⟨b, hAJ hb⟩
      apply Finset.mem_image.mpr
      refine ⟨s(a', b'), ?_, ?_⟩
      · exact SimpleGraph.mem_edgeFinset.mpr hadj
      · simpa only [rootPair, Sym2.map_mk, Sym2.toFinset_mk_eq, a', b'] using hApair.symm
  calc
    (representativeEdgePairs G J p).card = (H.edgeFinset.image rootPair).card := by
      rw [himage]
    _ = H.edgeFinset.card := Finset.card_image_of_injective _ hinj

/-- Private representatives transfer common-neighbor uniqueness to their root graph. -/
theorem representativeGraph_commonNeighborUnique {I J : Finset V}
    (hc4 : CommonNeighborUnique G) (hJI : J ⊆ I) (p : V → V)
    (hp : ∀ v ∈ J, PrivateNeighbor G I v (p v)) :
    CommonNeighborUnique (representativeGraph G J p) := by
  have hinj : Function.Injective (fun v : J => p (v : V)) := by
    intro v w hvw
    exact Subtype.ext
      (private_representatives_injective G hJI p hp v.property w.property hvw)
  intro a c b d hac hab hcb had hcd
  apply hinj
  have hacp : p (a : V) ≠ p (c : V) := fun heq => hac (hinj heq)
  exact hc4 hacp hab hcb had hcd

/-- The representative edge budget is bounded by a genuine C4-free edge estimate. -/
theorem representativeEdgePairs_card_sq_le {I J : Finset V}
    (hC4 : ¬ (cycleGraph 4).IsContained G) (hJI : J ⊆ I) (p : V → V)
    (hp : ∀ v ∈ J, PrivateNeighbor G I v (p v)) :
    (representativeEdgePairs G J p).card ^ 2 ≤ J.card ^ 3 := by
  classical
  have hc4 := representativeGraph_commonNeighborUnique G
    ((not_cycleFour_contained_iff G).mp hC4) hJI p hp
  have hC4' : ¬ (cycleGraph 4).IsContained (representativeGraph G J p) :=
    (not_cycleFour_contained_iff (representativeGraph G J p)).mpr hc4
  have hedge := edge_card_sq_le_card_cube (representativeGraph G J p) hC4'
  rw [← representativeEdgePairs_card_eq G J p] at hedge
  simpa using hedge

/-- A quantitative charge bound for vertices whose full trace has private representatives. -/
theorem private_charge_card_sq_bound [Fintype V]
    (hC4 : ¬ (cycleGraph 4).IsContained G) {I J Q : Finset V}
    (hI : G.IsMaximumIndepSet I) (hJI : J ⊆ I) (p : V → V)
    (hp : ∀ v ∈ J, PrivateNeighbor G I v (p v))
    (hQ : ∀ q ∈ Q, TwoNeighborsIn G I q)
    (hsupport : ∀ q ∈ Q, ∀ v ∈ I, G.Adj q v → v ∈ J) :
    (Q.card - J.card) ^ 2 ≤ J.card ^ 3 := by
  classical
  have hcount := private_charge_card_bound G hC4 hI hJI p hp hQ hsupport
  have hsingle : (singletonPrivateRoots G I J).card ≤ J.card :=
    Finset.card_filter_le _ _
  have hsub : Q.card - J.card ≤ (representativeEdgePairs G J p).card := by omega
  have hsq :
      (Q.card - J.card) ^ 2 ≤ (representativeEdgePairs G J p).card ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hsub hsub
  exact hsq.trans (representativeEdgePairs_card_sq_le G hC4 hJI p hp)

end Erdos159Research
