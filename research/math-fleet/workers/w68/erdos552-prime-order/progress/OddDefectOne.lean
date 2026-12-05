import OddPartnerBlock
import PartnerCoordinates
import DefectOneEdgeParity

namespace W68DefectOneCoordinates

open SimpleGraph W68DefectOnePartner W68DefectOneQuotient

/-- For odd regular degree greater than one, defect one is impossible.
The local matching proof is also known from the C4-versus-star Ramsey
literature. Here the partner-antisymmetric signed adjacency gives the contradiction. -/
theorem odd_defect_one_impossible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1<k) (odd : Odd k)
    (reg : G.IsRegularOfDegree k) (free : ¬ (cycleGraph 4).IsContained G)
    (order : Fintype.card V=k*(k-1)+2) : False := by
  classical
  obtain ⟨T,inv,fix,leave⟩ := exists_partner_automorphism G reg free order
  obtain ⟨P,e,flip⟩ := exists_coordinates (T:V→V) inv fix
  let F := G.comap e
  let iso : F ≃g G := SimpleGraph.Iso.comap e G
  obtain ⟨b,hb⟩ := odd
  have twice : (Fintype.card P)*2 = Fintype.card V := by
    simpa only [Fintype.card_prod, Fintype.card_bool] using Fintype.card_congr e
  have km : k-1=2*b := by omega
  have vertices : Fintype.card V=2*(k*b+1) := by rw [order,km]; ring
  have pairs : Fintype.card P=k*b+1 := by omega
  let ce (x y : P × Bool) : F.commonNeighbors x y ≃ G.commonNeighbors (e x) (e y) := {
    toFun := fun z => ⟨e z.1,z.2⟩
    invFun := fun z => ⟨e.symm z.1, by
      change G.Adj (e x) (e (e.symm z.1)) ∧ G.Adj (e y) (e (e.symm z.1))
      simpa only [e.apply_symm_apply] using z.2⟩
    left_inv := fun z => Subtype.ext (e.symm_apply_apply z.1)
    right_inv := fun z => Subtype.ext (e.apply_symm_apply z.1) }
  apply odd_partner_graph_impossible F k b hk pairs
  · intro i j
    change G.Adj (e (i,true)) (e (j,true)) ↔ G.Adj (e (i,false)) (e (j,false))
    simpa only [flip] using
      (T.map_adj_iff : G.Adj (T (e (i,false))) (T (e (j,false))) ↔ _)
  · intro i j
    change G.Adj (e (i,true)) (e (j,false)) ↔ G.Adj (e (i,false)) (e (j,true))
    simpa only [flip] using
      (T.map_adj_iff : G.Adj (T (e (i,false))) (T (e (j,true))) ↔ _)
  · intro i
    change G.Adj (e (i,false)) (e (i,true))
    simpa only [flip] using
      (partner_edge_iff_odd G reg free T leave (e (i,false))).mpr ⟨b,hb⟩
  · intro i
    exact (iso.degree_eq (i,false)).symm.trans (reg _)
  · intro i
    rw [Fintype.card_congr (ce (i,false) (i,true)), ← Set.toFinset_card]
    have no := ((leave (e (i,false)) (T (e (i,false)))).mpr rfl).2
    rw [flip] at no
    change G.commonNeighbors (e (i,false)) (e (i,true))=∅ at no
    simp [no]
  · intro i j ij a
    have diff : e (i,false)≠e (j,a) := fun h => ij (congrArg Prod.fst (e.injective h))
    have nonpartner : e (j,a)≠T (e (i,false)) := by
      rw [flip]
      exact fun h => ij (congrArg Prod.fst (e.injective h)).symm
    have reach : (G.commonNeighbors (e (i,false)) (e (j,a))).Nonempty := by
      apply Set.nonempty_iff_ne_empty.mpr
      exact fun zero => nonpartner ((leave _ _).mp ⟨diff,zero⟩)
    obtain ⟨u,hu⟩ := reach
    rw [Fintype.card_congr (ce (i,false) (j,a))]
    have pos : 0<Fintype.card (G.commonNeighbors (e (i,false)) (e (j,a))) :=
      Fintype.card_pos_iff.mpr ⟨⟨u,hu⟩⟩
    have le := W18Counting.card_commonNeighbors_le_one G free diff
    omega

end W68DefectOneCoordinates
