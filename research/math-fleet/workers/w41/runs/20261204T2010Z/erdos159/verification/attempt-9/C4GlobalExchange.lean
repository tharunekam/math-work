import C4IndependentCounting

/-!
# Global exchanges for a maximum independent set

These lemmas apply to every finite simple graph. They do not assume C4-freeness.
An independent set outside a maximum independent set can replace all of its
neighbors in that maximum set, so it cannot have larger cardinality than that
neighbor support. Maximum cardinality, rather than maximality, is essential.
-/

namespace Erdos159Research

open SimpleGraph Finset

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- The vertices of `I` adjacent to at least one vertex of `J`. -/
noncomputable def anchorSupport (I J : Finset V) : Finset V := by
  classical
  exact I.filter (fun v => ∃ w ∈ J, G.Adj v w)

@[simp] theorem mem_anchorSupport {I J : Finset V} {v : V} :
    v ∈ anchorSupport G I J ↔ v ∈ I ∧ ∃ w ∈ J, G.Adj v w := by
  classical
  simp only [anchorSupport, Finset.mem_filter]

theorem anchorSupport_subset (I J : Finset V) : anchorSupport G I J ⊆ I := by
  intro v hv
  exact ((mem_anchorSupport G).mp hv).1

/--
An independent outside family whose neighbors in `I` all lie in `T ⊆ I`
has at most `|T|` vertices: otherwise it could replace `T` and enlarge `I`.
-/
theorem maximum_independent_exchange_card [Finite V] {I J T : Finset V}
    (hI : G.IsMaximumIndepSet I) (hJ : G.IsIndepSet J)
    (hIJ : Disjoint I J) (hTI : T ⊆ I)
    (hsupport : ∀ v ∈ I, ∀ w ∈ J, G.Adj v w → v ∈ T) :
    J.card ≤ T.card := by
  classical
  have hcross : ∀ v ∈ I \ T, ∀ w ∈ J, ¬ G.Adj v w := by
    intro v hv w hw hadj
    exact (Finset.mem_sdiff.mp hv).2
      (hsupport v (Finset.mem_sdiff.mp hv).1 w hw hadj)
  have hR : G.IsIndepSet ((I \ T) ∪ J : Finset V) := by
    intro v hv w hw hvw
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_union.mp hw with hw | hw
      · exact hI.isIndepSet (Finset.mem_sdiff.mp hv).1
          (Finset.mem_sdiff.mp hw).1 hvw
      · exact hcross v hv w hw
    · rcases Finset.mem_union.mp hw with hw | hw
      · intro hadj
        exact hcross w hw v hv hadj.symm
      · exact hJ hv hw hvw
  have hdisjoint : Disjoint (I \ T) J := by
    apply Finset.disjoint_left.mpr
    intro v hv hvJ
    exact Finset.disjoint_left.mp hIJ (Finset.mem_sdiff.mp hv).1 hvJ
  have hmaximum := hI.maximum ((I \ T) ∪ J) hR
  rw [Finset.card_union_of_disjoint hdisjoint] at hmaximum
  have hsplit : (I \ T).card + T.card = I.card :=
    Finset.card_sdiff_add_card_eq_card hTI
  omega

/--
Exact global exchange bound: an independent outside family has cardinality at
most the number of vertices it neighbors inside the maximum independent set.
-/
theorem maximum_independent_exchange_support [Finite V] {I J : Finset V}
    (hI : G.IsMaximumIndepSet I) (hJ : G.IsIndepSet J)
    (hIJ : Disjoint I J) : J.card ≤ (anchorSupport G I J).card := by
  apply maximum_independent_exchange_card G hI hJ hIJ (anchorSupport_subset G I J)
  intro v hv w hw hadj
  exact (mem_anchorSupport G).mpr ⟨hv, w, hw, hadj⟩

/-- Equivalent support-containment form with a specified subset of `I`. -/
theorem maximum_independent_exchange_support_subset [Finite V] {I J T : Finset V}
    (hI : G.IsMaximumIndepSet I) (hJ : G.IsIndepSet J)
    (hIJ : Disjoint I J) (hTI : T ⊆ I)
    (hsupport : anchorSupport G I J ⊆ T) : J.card ≤ T.card := by
  apply maximum_independent_exchange_card G hI hJ hIJ hTI
  intro v hv w hw hadj
  exact hsupport ((mem_anchorSupport G).mpr ⟨hv, w, hw, hadj⟩)

end Erdos159Research
