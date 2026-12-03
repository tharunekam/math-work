import PivotData
import SpokeGaps
import ContactArithmetic

namespace W07Niko

open SimpleGraph
namespace Spreading

variable {V I : Type*} {G : SimpleGraph V} {base : I → V}

lemma long_contact_spoke [Fintype I] [DecidableEq I] (S : Spreading G base) {i j : I}
    (hi : (S.leg i).path.length ≠ 0) (hj : j ∈ S.foreignBases i ∪ insert i (S.trivialRows i)) :
    ∃ W : S.Spoke i j (decide (j ∈ S.foreignBases i)),
      (if j ∈ S.foreignBases i then (S.contacts i j).card else 1) ≤ W.route.length := by
  by_cases hA : j ∈ S.foreignBases i
  · obtain ⟨hn, hne⟩ := S.mem_foreignBases.mp hA
    have ht : decide (j ∈ S.foreignBases i) = true := decide_eq_true hA
    rw [ht, if_pos hA]
    exact S.exists_A_spoke hn hne
  · have hB := (Finset.mem_union.mp hj).resolve_left hA
    have adj : G.Adj (base j) (S.hub i false) := by
      rcases Finset.mem_insert.mp hB with rfl | h
      · exact S.base_adj_hub hi
      · exact (S.mem_trivialRows.mp h).2
    have ht : decide (j ∈ S.foreignBases i) = false := decide_eq_false hA
    rw [ht, if_neg hA]
    exact ⟨S.BSpoke adj, show 1 ≤ adj.toWalk.length by simp⟩

end Spreading

variable {V : Type*} {G : SimpleGraph V}

theorem long_pivot_degree {u v : V} [Fintype V] [DecidableRel G.Adj] {P : G.Walk u v}
    (hP : P.IsPath) (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (S : Spreading G (fun i : Fin (P.length+1) ↦ P.getVert i.val)) (hS : S.Extremal)
    (i : Fin (P.length+1)) (hl : 2 ≤ (S.leg i).path.length) :
    G.degree (S.leg i).tip + (S.trivialRows i).card ≤ P.length := by
  classical
  have hA : i ∉ S.foreignBases i := by simp
  have hB : i ∉ S.trivialRows i := fun h ↦ by
    obtain ⟨h0,_⟩ := S.mem_trivialRows.mp h
    omega
  apply Nikoghosyan.Contacts.long_leg_contact_bound (S.foreignBases i) (S.trivialRows i) i
      Fin.val (fun j ↦ (S.contacts i j).card) P.length (S.leg i).path.length
      (G.degree (S.leg i).tip) hA hB (S.A_B_disjoint hS hl) (fun _ _ h ↦ h) hl
      (pivot_twice_length_le hP hmax S i)
  · rw [S.degree_eq_own_add_foreign hS i]
    exact Nat.add_le_add_right (S.own_contacts_card i) _
  · intro a ha b hb hab
    have hi : (S.leg i).path.length ≠ 0 := by omega
    obtain ⟨J, hJ⟩ := S.long_contact_spoke hi ha
    obtain ⟨K, hK⟩ := S.long_contact_spoke hi hb
    exact spoke_pair_gap hP hmax S hi hab J K hJ hK

end W07Niko
