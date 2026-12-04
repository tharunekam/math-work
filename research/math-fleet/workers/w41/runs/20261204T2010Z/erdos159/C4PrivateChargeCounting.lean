import C4PrivateCharging

/-!
# A finite private-neighbor charge budget

This proves the finite inequality for multi-neighbor vertices whose entire
independent-set trace lies among roots with selected private representatives.
The representative edge budget is expressed as literal two-element root
subsets whose representatives are adjacent, so each undirected edge is counted
once. Vertices with a neighbor at a zero-private root are outside this bound.
-/

namespace Erdos159Research

open SimpleGraph Finset

universe u
variable {V : Type u} (G : SimpleGraph V)

noncomputable def singletonPrivateRoots [Fintype V] (I J : Finset V) : Finset V := by
  classical
  exact J.filter (fun v => (privateFinset G I v).card = 1)

noncomputable def representativeEdgePairs (J : Finset V) (p : V → V) : Finset (Finset V) := by
  classical
  exact (J.powersetCard 2).filter
    (fun A => ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.Adj (p u) (p v))

/--
Each covered multi-neighbor vertex charges either a singleton private fiber
or an adjacent pair of representatives. Both kinds of charge have fibers of
size at most one.
-/
theorem private_charge_card_bound [Fintype V]
    (hC4 : ¬ (cycleGraph 4).IsContained G) {I J Q : Finset V}
    (hI : G.IsMaximumIndepSet I) (hJI : J ⊆ I) (p : V → V)
    (hp : ∀ v ∈ J, PrivateNeighbor G I v (p v))
    (hQ : ∀ q ∈ Q, TwoNeighborsIn G I q)
    (hsupport : ∀ q ∈ Q, ∀ v ∈ I, G.Adj q v → v ∈ J) :
    Q.card ≤ (singletonPrivateRoots G I J).card + (representativeEdgePairs G J p).card := by
  classical
  let S := singletonPrivateRoots G I J
  let E := representativeEdgePairs G J p
  let vertexFiber : V → Finset V :=
    fun v => Q.filter (fun q => G.Adj q v ∧ G.Adj q (p v))
  let edgeFiber : Finset V → Finset V :=
    fun A => Q.filter (fun q => ∀ v ∈ A, G.Adj q v)
  have hvertexFiber : ∀ v ∈ S, (vertexFiber v).card ≤ 1 := by
    intro v hv
    have hvJ : v ∈ J := (Finset.mem_filter.mp hv).1
    apply Finset.card_le_one.mpr
    intro q hq r hr
    have hq' := (Finset.mem_filter.mp hq).2
    have hr' := (Finset.mem_filter.mp hr).2
    exact vertex_charge_unique G hC4 (hp v hvJ) hq'.1 hq'.2 hr'.1 hr'.2
  have hedgeFiber : ∀ A ∈ E, (edgeFiber A).card ≤ 1 := by
    intro A hA
    have hcard : A.card = 2 :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    apply Finset.card_le_one.mpr
    intro q hq r hr
    have hq' := (Finset.mem_filter.mp hq).2
    have hr' := (Finset.mem_filter.mp hr).2
    exact edge_charge_unique G hC4 huv (hq' u (by simp)) (hq' v (by simp))
      (hr' u (by simp)) (hr' v (by simp))
  have hvertexCount : (S.biUnion vertexFiber).card ≤ S.card := by
    simpa only [Nat.mul_one] using Finset.card_biUnion_le_card_mul S vertexFiber 1 hvertexFiber
  have hedgeCount : (E.biUnion edgeFiber).card ≤ E.card := by
    simpa only [Nat.mul_one] using Finset.card_biUnion_le_card_mul E edgeFiber 1 hedgeFiber
  have hcover : Q ⊆ S.biUnion vertexFiber ∪ E.biUnion edgeFiber := by
    intro q hq
    let T : Finset V := I.filter (G.Adj q)
    have htrace : ∀ v, v ∈ T ↔ v ∈ I ∧ G.Adj q v := fun _ => Finset.mem_filter
    have hTJ : T ⊆ J := by
      intro v hv
      exact hsupport q hq v ((htrace v).mp hv).1 ((htrace v).mp hv).2
    have hpT : ∀ v ∈ T, PrivateNeighbor G I v (p v) :=
      fun v hv => hp v (hTJ hv)
    by_cases hvertex : ∃ v ∈ T, G.Adj q (p v)
    · obtain ⟨v, hv, hqp⟩ := hvertex
      have hvJ : v ∈ J := hTJ hv
      have hqv : G.Adj q v := ((htrace v).mp hv).2
      have hsingle := privateFinset_eq_singleton_of_charge G hC4 hI (hQ q hq)
        (hJI hvJ) (hp v hvJ) hqv hqp
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_biUnion.mpr
      refine ⟨v, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨hvJ, ?_⟩
        simp only [hsingle, Finset.card_singleton]
      · exact Finset.mem_filter.mpr ⟨hq, hqv, hqp⟩
    · have havoid : ∀ v ∈ T, ¬ G.Adj q (p v) := by
        intro v hv hadj
        exact hvertex ⟨v, hv, hadj⟩
      obtain ⟨u, hu, v, hv, huv, hpedge⟩ :=
        representative_edge_of_avoidance G hI q p htrace (hQ q hq) hpT havoid
      have huJ : u ∈ J := hTJ hu
      have hvJ : v ∈ J := hTJ hv
      have hpair : ({u, v} : Finset V) ∈ J.powersetCard 2 := by
        apply Finset.mem_powersetCard.mpr
        constructor
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact huJ
          · rcases Finset.mem_singleton.mp ha with rfl
            exact hvJ
        · simp [huv]
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_biUnion.mpr
      refine ⟨{u, v}, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨hpair, ?_⟩
        exact ⟨u, by simp, v, by simp, huv, hpedge⟩
      · apply Finset.mem_filter.mpr
        refine ⟨hq, ?_⟩
        intro a ha
        rcases Finset.mem_insert.mp ha with hau | ha
        · simpa only [hau] using ((htrace u).mp hu).2
        · have hav : a = v := Finset.mem_singleton.mp ha
          simpa only [hav] using ((htrace v).mp hv).2
  calc
    Q.card ≤ (S.biUnion vertexFiber ∪ E.biUnion edgeFiber).card := Finset.card_le_card hcover
    _ ≤ (S.biUnion vertexFiber).card + (E.biUnion edgeFiber).card := Finset.card_union_le _ _
    _ ≤ S.card + E.card := Nat.add_le_add hvertexCount hedgeCount

end Erdos159Research
