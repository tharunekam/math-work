import UnitLeg
import LongPivot
import IncidenceBalance
import IntegrationArithmetic

namespace W07Niko

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {u v : V}

/-- The correction from trivial roots is paid for by the positive legs, so the terminal
degrees in the outside graph have average at most the length of the longest spine. -/
theorem spreading_degree_sum {P : G.Walk u v} (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (S : Spreading G (fun i : Fin (P.length + 1) ↦ P.getVert i.val)) (hS : S.Extremal) :
    (∑ i, G.degree (S.leg i).tip) ≤ (P.length + 1) * P.length := by
  classical
  let A := Finset.univ.filter fun i ↦ (S.leg i).path.length ≠ 0
  have memA (i) : i ∈ A ↔ (S.leg i).path.length ≠ 0 := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  have pos (i) (hi : i ∈ A) : G.degree (S.leg i).tip + (S.trivialRows i).card ≤ P.length := by
    have hn := (memA i).mp hi
    by_cases hu : (S.leg i).path.length = 1
    · exact unit_leg_degree_bound hP hmax S hS i hu
    · exact long_pivot_degree hP hmax S hS i (by omega)
  have zero (i) (hi : i ∉ A) : G.degree (S.leg i).tip ≤ P.length + (S.incidentLegs i).card := by
    have hz : (S.leg i).path.length = 0 := Classical.byContradiction (fun h ↦ hi ((memA i).mpr h))
    have he : P.getVert i.val = (S.leg i).tip := Walk.eq_of_length_eq_zero hz
    have h := S.trivial_degree hS i hz
    rw [← he]
    simpa only [Fintype.card_fin, Nat.add_sub_cancel] using h
  simpa only [Fintype.card_fin] using
    degree_sum_from_active_inactive A (fun i ↦ G.degree (S.leg i).tip)
      (fun i ↦ (S.trivialRows i).card) (fun i ↦ (S.incidentLegs i).card) P.length
      pos zero (S.incidence_balance A memA)

end W07Niko
