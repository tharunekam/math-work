import DefectOnePartner

/-! The neighbor-induced graph is a matching, with the possible partner
vertex as its only isolated point. Handshaking determines whether the
partner edge is present. The local counting argument generalizes the W68
degree-four proof in FourNecessary. -/

namespace W68DefectOnePartner

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In an even degree the partner lies outside the neighborhood. In an odd
degree its edge is exactly the uncovered incident edge. -/
theorem partner_edge_iff_odd {k : ℕ} (regular : G.IsRegularOfDegree k)
    (free : ¬ (cycleGraph 4).IsContained G)
    (T : V → V) (leave : ∀ v w, (W18Defect.defectGraph G).Adj v w ↔ w = T v)
    (v : V) : G.Adj v (T v) ↔ Odd k := by
  classical
  let H := G.induce (G.neighborSet v)
  have total : Fintype.card (G.neighborSet v) = k :=
    (G.card_neighborSet_eq_degree v).trans (regular v)
  have other (w : G.neighborSet v) (hne : w.val ≠ T v) : H.degree w = 1 := by
    have vw : G.Adj v w.val := w.property
    have nonempty : (G.commonNeighbors v w.val).Nonempty := by
      apply Set.nonempty_iff_ne_empty.mpr
      exact fun empty => hne ((leave v w.val).mp ⟨vw.ne, empty⟩)
    obtain ⟨u, hu⟩ := nonempty
    have pos : 0 < H.degree w := (H.degree_pos_iff_exists_adj w).mpr ⟨⟨u, hu.1⟩, hu.2⟩
    have bound : H.degree w ≤ 1 := by
      rw [← H.card_neighborFinset_eq_degree, Finset.card_le_one]
      intro a ha b hb
      apply Subtype.ext
      exact W18Counting.common_neighbor_unique G free vw.ne a.property
        ((H.mem_neighborFinset w a).mp ha) b.property ((H.mem_neighborFinset w b).mp hb)
    omega
  have hand := H.sum_degrees_eq_twice_card_edges
  by_cases edge : G.Adj v (T v)
  · let x : G.neighborSet v := ⟨T v, edge⟩
    have isolated : H.degree x = 0 := by
      by_contra hn
      obtain ⟨u, hu⟩ := (H.degree_pos_iff_exists_adj x).mp (Nat.pos_of_ne_zero hn)
      have mem : u.val ∈ G.commonNeighbors v (T v) := ⟨u.property, hu⟩
      rw [((leave v (T v)).mpr rfl).2] at mem
      exact mem
    have sum : ∑ w, H.degree w = k - 1 := by
      calc
        _ = (∑ w ∈ univ.erase x, H.degree w) + H.degree x :=
          (Finset.sum_erase_add _ _ (Finset.mem_univ x)).symm
        _ = (∑ _w ∈ univ.erase x, 1) + 0 := by
          rw [isolated]
          congr 1
          apply Finset.sum_congr rfl
          intro w hw
          exact other w (fun h => (Finset.mem_erase.mp hw).1 (Subtype.ext h))
        _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ x), total]
    have pos : 0 < k := (regular v) ▸ (G.degree_pos_iff_exists_adj v).mpr ⟨T v, edge⟩
    exact ⟨fun _ => ⟨H.edgeFinset.card, by omega⟩, fun _ => edge⟩
  · have all_one (w : G.neighborSet v) : H.degree w = 1 :=
      other w (fun he => edge (he ▸ w.property))
    have sum : ∑ w, H.degree w = k := by simp [all_one, total]
    refine ⟨fun h => (edge h).elim, ?_⟩
    rintro ⟨j, hj⟩
    omega

#print axioms W68DefectOnePartner.partner_edge_iff_odd

end W68DefectOnePartner
