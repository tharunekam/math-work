import OMAReductions.R_Arxiv_2606_03696_bondy_conjecture_R1_H1_R1
import CycleBounds
import SpreadingRoutes
import DegreeSum

open SimpleGraph Arxiv.«2606.03696»
open scoped BigOperators

/-- Nikoghosyan's longest-cycle bound, stated exactly as the registered child.
The extremal spreading controls degrees outside the cycle; its terminal routes
then pack the incidences on the longest cycle. -/
theorem OMA.solution : OMA.R_Arxiv_2606_03696_bondy_conjecture_R1_H1_R1.H1 := by
  classical
  intro V _ _ G _ a C hC hlong u v P hP hmaxSupport
  let base : Fin (P.length + 1) → offWalk C := fun i => P.getVert i.val
  have hb : Function.Injective base := by
    intro i j h
    apply Fin.ext
    exact hP.getVert_injOn (Nat.le_of_lt_succ i.isLt)
      (Nat.le_of_lt_succ j.isLt) h
  obtain ⟨S, hS⟩ := W07Niko.Spreading.exists_extremal
    (G := G.induce (offWalk C)) hb
  have hmax {x y : offWalk C} (Q : (G.induce (offWalk C)).Walk x y)
      (hQ : Q.IsPath) : Q.length ≤ P.length := by
    have h := hmaxSupport x y Q hQ
    simpa only [Walk.length_support, Nat.add_le_add_iff_right] using h
  have outside := W07Niko.spreading_degree_sum hP hmax S hS
  let d : Fin (P.length + 1) → ℕ := fun i => (G.induce (offWalk C)).degree (S.leg i).tip
  let z : Fin (P.length + 1) → ℕ :=
    fun i => (W07Niko.onCycleNeighbors C (S.leg i).tip.val).card
  let U := Finset.univ.biUnion fun i => W07Niko.onCycleNeighbors C (S.leg i).tip.val
  have degree (i : Fin (P.length + 1)) : G.minDegree ≤ d i + z i := by
    have h := G.minDegree_le_degree (S.leg i).tip.val
    rw [W07Niko.degree_split_cycle (s := offWalk C) (fun _ => Iff.rfl)] at h
    simpa only [d, z, Nat.add_comm] using h
  have routes := W07Niko.routes_of_induced (C := C) (s := offWalk C)
    (fun _ hx => hx) (W07Niko.spreading_terminal_routes hP S)
  have packing : (∑ i, z i) + U.card ≤ C.length :=
    W07Niko.attachments_bound hC hlong routes
  have member (i : Fin (P.length + 1)) : z i ≤ U.card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  have result := W07Niko.circumference_from_degree_and_incidence
    (P.length + 1) G.minDegree C.length U.card (by omega) d z degree
    (by simpa only [Nat.add_sub_cancel] using outside) packing member
  simpa only [Walk.length_support] using result
