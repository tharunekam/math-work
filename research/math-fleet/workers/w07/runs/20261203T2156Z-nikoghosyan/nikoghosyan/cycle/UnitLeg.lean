import SpokeGaps
import ContactArithmetic
import PivotData

namespace W07Niko

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {u v : V}

/-- A pivot leg with exactly one edge pays for the trivial bases adjacent to
its endpoint. All contact spokes join at this same endpoint. -/
theorem unit_leg_degree_bound {P : G.Walk u v} (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (S : Spreading G (fun i : Fin (P.length+1) => P.getVert i.val)) (hS : S.Extremal)
    (i : Fin (P.length+1)) (hl : (S.leg i).path.length = 1) :
    G.degree (S.leg i).tip + (S.trivialRows i).card ≤ P.length := by
  classical
  let A := S.foreignBases i
  let B := insert i A
  let wt (j : Fin (P.length+1)) := (S.contacts i j).card
  have ha : (S.leg i).path.length ≠ 0 := by omega
  have hi : i ∉ A := by simp [A]
  have own : wt i = 1 := S.unit_own_card hl
  have spoke (j : Fin (P.length+1)) (hj : j ∈ B) :
      ∃ t : Bool, ∃ J : S.Spoke i j t, wt j ≤ J.route.length := by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · let J := S.BSpoke (S.base_adj_hub ha)
      refine ⟨false, J, ?_⟩
      simp [J, Spreading.BSpoke, own]
    · obtain ⟨hne, hnon⟩ := S.mem_foreignBases.mp hj
      obtain ⟨J, hJ⟩ := S.exists_A_spoke hne hnon
      exact ⟨true, J, hJ⟩
  refine Nikoghosyan.Contacts.unit_leg_contact_bound B i Fin.val wt P.length _ _
      (Finset.mem_insert_self _ _) own (fun _ _ h => h) ?_ ?_ (S.unit_B_card hl) ?_
  · have := pivot_twice_length_le hP hmax S i
    omega
  · rw [show B = insert i A from rfl, Finset.sum_insert hi]
    exact S.degree_eq_own_add_foreign hS i
  · intro j hj k hk hjk
    obtain ⟨s, J, hJ⟩ := spoke j hj
    obtain ⟨t, K, hK⟩ := spoke k hk
    have pair := spoke_pair_gap hP hmax S ha hjk J K hJ hK
    simpa [hl] using pair

end W07Niko
