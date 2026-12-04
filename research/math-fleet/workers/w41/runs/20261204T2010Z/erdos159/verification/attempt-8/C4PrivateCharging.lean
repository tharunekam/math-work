import C4PrivateExchange

/-!
# Exact ingredients of the private-neighbor charging argument

The charged vertex has two actual distinct neighbors in the maximum
independent set. This excludes equality with any private representative.
The trace hypothesis in the edge alternative is an equivalence, so the
resulting roots really are neighbors of the charged vertex.

These are research helpers only. They do not settle the zero-private-fiber
case and do not prove the exponent improvement in Erdős 159.
-/

namespace Erdos159Research

open SimpleGraph Finset

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Two actual, distinct neighbors in the specified finite set. -/
def TwoNeighborsIn (I : Finset V) (q : V) : Prop :=
  ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ G.Adj q a ∧ G.Adj q b

theorem twoNeighborsIn_not_mem {I : Finset V} (hI : G.IsIndepSet I)
    {q : V} (hq : TwoNeighborsIn G I q) : q ∉ I := by
  intro hqI
  obtain ⟨a, ha, _, _, _, hqa, _⟩ := hq
  exact hI hqI ha hqa.ne hqa

theorem twoNeighborsIn_ne_private {I : Finset V} {q v p : V}
    (hq : TwoNeighborsIn G I q) (hp : PrivateNeighbor G I v p) : q ≠ p := by
  obtain ⟨a, ha, b, hb, hab, hqa, hqb⟩ := hq
  intro heq
  apply two_neighbors_not_private G ha hb hab hqa hqb
  simpa [heq] using hp

/-- A vertex charge to `v` forces every private neighbor of `v` to be the chosen one. -/
theorem private_neighbor_eq_of_charge [Finite V]
    (hC4 : ¬ (cycleGraph 4).IsContained G) {I : Finset V}
    (hI : G.IsMaximumIndepSet I) {q v p r : V}
    (hq : TwoNeighborsIn G I q) (hv : v ∈ I)
    (hp : PrivateNeighbor G I v p) (hr : PrivateNeighbor G I v r)
    (hqv : G.Adj q v) (hqp : G.Adj q p) : r = p := by
  by_contra hrp
  have hpr : G.Adj p r :=
    private_neighbors_adj G hI hv hp hr (fun heq : p = r => hrp heq.symm)
  have hqr : q ≠ r := twoNeighborsIn_ne_private G hq hr
  have hpv : p = v := (not_cycleFour_contained_iff G).mp hC4 hqr
    hqp hpr.symm hqv hr.2.1.symm
  exact hp.2.1.ne hpv.symm

/-- The charged private fiber is literally a singleton. -/
theorem privateFinset_eq_singleton_of_charge [Fintype V]
    (hC4 : ¬ (cycleGraph 4).IsContained G) {I : Finset V}
    (hI : G.IsMaximumIndepSet I) {q v p : V}
    (hq : TwoNeighborsIn G I q) (hv : v ∈ I)
    (hp : PrivateNeighbor G I v p)
    (hqv : G.Adj q v) (hqp : G.Adj q p) : privateFinset G I v = {p} := by
  classical
  ext r
  constructor
  · intro hr
    apply Finset.mem_singleton.mpr
    exact private_neighbor_eq_of_charge G hC4 hI hq hv hp
      (Finset.mem_filter.mp hr).2 hqv hqp
  · intro hr
    rcases Finset.mem_singleton.mp hr with rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩

/-- The same root and its private representative cannot receive two distinct vertex charges. -/
theorem vertex_charge_unique (hC4 : ¬ (cycleGraph 4).IsContained G)
    {I : Finset V} {v p q r : V} (hp : PrivateNeighbor G I v p)
    (hqv : G.Adj q v) (hqp : G.Adj q p)
    (hrv : G.Adj r v) (hrp : G.Adj r p) : q = r := by
  exact (not_cycleFour_contained_iff G).mp hC4 hp.2.1.ne
    hqv.symm hqp.symm hrv.symm hrp.symm

/-- An unordered pair of distinct roots cannot receive two distinct edge charges. -/
theorem edge_charge_unique (hC4 : ¬ (cycleGraph 4).IsContained G)
    {u v q r : V} (huv : u ≠ v)
    (hqu : G.Adj q u) (hqv : G.Adj q v)
    (hru : G.Adj r u) (hrv : G.Adj r v) : q = r := by
  exact (not_cycleFour_contained_iff G).mp hC4 huv
    hqu.symm hqv.symm hru.symm hrv.symm

/-- If the charged vertex avoids its trace's representatives, two of those representatives meet. -/
theorem representative_edge_of_avoidance [Finite V] {I T : Finset V}
    (hI : G.IsMaximumIndepSet I) (q : V) (p : V → V)
    (htrace : ∀ v, v ∈ T ↔ v ∈ I ∧ G.Adj q v)
    (hq : TwoNeighborsIn G I q)
    (hp : ∀ v ∈ T, PrivateNeighbor G I v (p v))
    (havoid : ∀ v ∈ T, ¬ G.Adj q (p v)) :
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ G.Adj (p u) (p v) := by
  classical
  by_contra hedge
  have hpair : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ G.Adj (p u) (p v) := by
    intro u hu v hv huv hadj
    exact hedge ⟨u, hu, v, hv, huv, hadj⟩
  have hTI : T ⊆ I := fun v hv => ((htrace v).mp hv).1
  have hsupport : ∀ v ∈ I, G.Adj q v → v ∈ T :=
    fun v hv hqv => (htrace v).mpr ⟨hv, hqv⟩
  have hqI : q ∉ I := twoNeighborsIn_not_mem G hI.isIndepSet hq
  obtain ⟨a, ha, b, hb, hab, hqa, hqb⟩ := hq
  exact maximum_private_exchange_two_neighbors G hI hTI q p hqI hsupport hp hpair havoid
    ha hb hab hqa hqb

/-- Every multi-neighbor trace with private representatives has a singleton-root or edge charge. -/
theorem private_charge_alternative [Fintype V]
    (hC4 : ¬ (cycleGraph 4).IsContained G) {I T : Finset V}
    (hI : G.IsMaximumIndepSet I) (q : V) (p : V → V)
    (htrace : ∀ v, v ∈ T ↔ v ∈ I ∧ G.Adj q v)
    (hq : TwoNeighborsIn G I q)
    (hp : ∀ v ∈ T, PrivateNeighbor G I v (p v)) :
    (∃ v ∈ T, G.Adj q (p v) ∧ privateFinset G I v = {p v}) ∨
      (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ G.Adj (p u) (p v)) := by
  classical
  by_cases hvertex : ∃ v ∈ T, G.Adj q (p v)
  · obtain ⟨v, hv, hqp⟩ := hvertex
    have hvI := ((htrace v).mp hv).1
    have hqv := ((htrace v).mp hv).2
    exact Or.inl ⟨v, hv, hqp,
      privateFinset_eq_singleton_of_charge G hC4 hI hq hvI (hp v hv) hqv hqp⟩
  · apply Or.inr
    apply representative_edge_of_avoidance G hI q p htrace hq hp
    intro v hv hqp
    exact hvertex ⟨v, hv, hqp⟩

end Erdos159Research
