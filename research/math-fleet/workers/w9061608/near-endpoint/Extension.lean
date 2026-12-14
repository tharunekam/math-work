import LocalRules

/-! A nearly longest path can force all neighbors of its endpoint to be named. -/
namespace W9061608.LongestExtension
open W402.LongestPath SimpleGraph

def check (d : Diagram) (n : Nat) (u : Fin d.size) (front : List Nat) : Bool :=
  let child := d.addFresh u.val
  let path := front ++ [d.size]
  child.checkPath n path && path.all fun i =>
    if i = u.val ∨ i = d.size then true
    else (W402.EndpointMasks.forbiddenEndpoints child.neighbors d.size).testBit i

theorem covered_of_check {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : Diagram} (real : d.Real G.Adj (fun v => G.degree v)) (n : Nat)
    (u : Fin d.size) (front : List Nat) (verified : check d n u front = true)
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ n)
    (floor : ∀ v, 2 ≤ G.degree v) (free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G) :
    ∀ w : V, G.Adj (real.name u) w → ∃ i, real.name i = w := by
  classical
  intro w adjacent
  by_contra unseen
  have fresh : ∀ i, real.name i ≠ w := fun i same => unseen ⟨i,same⟩
  let child := d.addFresh u.val
  obtain ⟨newer⟩ := Diagram.real_addFresh real u w fresh adjacent (fun h => h.symm)
  let last : Fin child.size := ⟨d.size,Nat.lt_succ_self _⟩
  let y := newer.name last
  have lastLabel : child.label newer y d.size = y := by
    change (if h : d.size < child.size then newer.name ⟨d.size,h⟩ else y) = y
    rw [dif_pos last.isLt]
  have path : child.checkPath n (front ++ [d.size]) = true := (Bool.and_eq_true_iff.mp verified).1
  have guards : ((front ++ [d.size]).all fun i =>
      if i = u.val ∨ i = d.size then true
      else (W402.EndpointMasks.forbiddenEndpoints child.neighbors d.size).testBit i) = true :=
    (Bool.and_eq_true_iff.mp verified).2
  have singleton : G.neighborFinset y ⊆ {child.label newer y u.val} := by
    intro v mem
    have edge := (G.mem_neighborFinset _ _).mp mem
    have atLast : G.Adj (child.label newer y d.size) v := by rw [lastLabel]; exact edge
    obtain ⟨i,member,same⟩ := Diagram.no_unnamed_endpoint_neighbor newer y path maximal atLast
    change child.label newer y i = v at same
    by_cases pivot : i = u.val
    · apply Finset.mem_singleton.mpr
      simpa only [pivot] using same.symm
    · by_cases endIndex : i = d.size
      · have loop : y = v := by
          rw [endIndex,lastLabel] at same
          exact same
        exact False.elim (edge.ne loop)
      · have blocked := List.all_eq_true.mp guards i member
        rw [if_neg (not_or.mpr ⟨pivot,endIndex⟩)] at blocked
        have actual : G.Adj (child.label newer y d.size) (child.label newer y i) := by
          rw [lastLabel,same]
          exact edge
        have clear := Diagram.real_target_survives_cycles G newer y last.isLt free actual
        rw [blocked] at clear
        contradiction
  have bound : G.degree y ≤ 1 := by
    simpa only [card_neighborFinset_eq_degree,Finset.card_singleton] using Finset.card_le_card singleton
  have low := floor y
  omega

end W9061608.LongestExtension
