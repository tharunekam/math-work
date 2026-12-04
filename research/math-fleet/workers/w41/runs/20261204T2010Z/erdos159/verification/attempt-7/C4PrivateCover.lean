import C4PrivateChargeCounting

/-!
# Covering the graph when every maximum-set vertex has a private representative

The final theorem explicitly assumes a private representative for every root
in the maximum independent set. This is a restricted structural hypothesis;
it is not asserted for arbitrary C4-free graphs. The singleton charge budget
is combined with the private-fiber count before bounding their total.
-/

namespace Erdos159Research

open SimpleGraph Finset
open scoped BigOperators

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Private vertices and singleton-root charges together cost at most two per root. -/
theorem private_union_add_singletons_le_twice [Fintype V] [DecidableEq V]
    (hC4 : ¬ (cycleGraph 4).IsContained G) {I : Finset V}
    (hI : G.IsMaximumIndepSet I) :
    (I.biUnion (privateFinset G I)).card + (singletonPrivateRoots G I I).card ≤
      2 * I.card := by
  classical
  have hc4 := (not_cycleFour_contained_iff G).mp hC4
  have hpoint : ∀ v ∈ I,
      (privateFinset G I v).card +
        (if (privateFinset G I v).card = 1 then 1 else 0) ≤ 2 := by
    intro v hv
    have hcard := privateFinset_card_le_two G hc4 hI hv
    split_ifs with hone <;> omega
  have hprivate : (I.biUnion (privateFinset G I)).card ≤
      ∑ v ∈ I, (privateFinset G I v).card := Finset.card_biUnion_le
  have hsingle : (singletonPrivateRoots G I I).card =
      ∑ v ∈ I, if (privateFinset G I v).card = 1 then (1 : ℕ) else 0 := by
    simpa only [singletonPrivateRoots] using
      Finset.card_filter (fun v => (privateFinset G I v).card = 1) I
  calc
    (I.biUnion (privateFinset G I)).card + (singletonPrivateRoots G I I).card ≤
        (∑ v ∈ I, (privateFinset G I v).card) +
          ∑ v ∈ I, if (privateFinset G I v).card = 1 then (1 : ℕ) else 0 :=
      Nat.add_le_add hprivate hsingle.le
    _ = ∑ v ∈ I, ((privateFinset G I v).card +
        (if (privateFinset G I v).card = 1 then 1 else 0)) :=
      (Finset.sum_add_distrib).symm
    _ ≤ ∑ _v ∈ I, 2 := Finset.sum_le_sum hpoint
    _ = 2 * I.card := by simp [Nat.mul_comm]

/--
If every vertex of a maximum independent set has a specified private
representative, all vertices are covered with cost `3 * |I|` plus the
unordered representative-edge budget. The all-roots-private assumption
is essential to the application of the charge bound to every multi-neighbor
vertex; it is retained explicitly.
-/
theorem all_private_card_le_three_mul_add_edges [Fintype V]
    (hC4 : ¬ (cycleGraph 4).IsContained G) {I : Finset V}
    (hI : G.IsMaximumIndepSet I) (p : V → V)
    (hp : ∀ v ∈ I, PrivateNeighbor G I v (p v)) :
    Fintype.card V ≤ 3 * I.card + (representativeEdgePairs G I p).card := by
  classical
  let P : Finset V := I.biUnion (privateFinset G I)
  let S : Finset V := singletonPrivateRoots G I I
  let E : Finset (Finset V) := representativeEdgePairs G I p
  let Q : Finset V := univ.filter (TwoNeighborsIn G I)
  have hprivate : P.card + S.card ≤ 2 * I.card :=
    private_union_add_singletons_le_twice G hC4 hI
  have hQ : Q.card ≤ S.card + E.card := by
    exact private_charge_card_bound G (I := I) (J := I) (Q := Q)
      hC4 hI (fun _ hv => hv) p hp
      (fun _ hq => (Finset.mem_filter.mp hq).2)
      (fun _ _ _ hv _ => hv)
  have hcover : (univ : Finset V) ⊆ (I ∪ P) ∪ Q := by
    intro x _hxuniv
    by_cases hx : x ∈ I
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx)))
    · obtain ⟨v, hv, hxv⟩ := maximum_independent_dominates G hI hx
      by_cases hw : ∃ w ∈ I, w ≠ v ∧ G.Adj x w
      · obtain ⟨w, hwI, hwv, hxw⟩ := hw
        apply Finset.mem_union.mpr
        right
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        exact ⟨v, hv, w, hwI, (fun h : v = w => hwv h.symm), hxv, hxw⟩
      · have hxprivate : PrivateNeighbor G I v x := by
          refine ⟨hx, hxv.symm, ?_⟩
          intro a ha hxa
          by_contra hav
          exact hw ⟨a, ha, hav, hxa⟩
        apply Finset.mem_union.mpr
        left
        apply Finset.mem_union.mpr
        right
        exact Finset.mem_biUnion.mpr
          ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxprivate⟩⟩
  have hcovercard := Finset.card_le_card hcover
  have hfirst := Finset.card_union_le I P
  have hsecond := Finset.card_union_le (I ∪ P) Q
  simp only [Finset.card_univ] at hcovercard
  change Fintype.card V ≤ 3 * I.card + E.card
  omega

end Erdos159Research
