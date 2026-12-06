import Ruliology.CellularAutomata.Rule30GateTrap

/-! Distinct Boolean labels make enumeration in the sponsor's original
deterministic gate automaton duplicate-free at every length. -/
namespace W51.SponsorTrapDistinct

open Ruliology.CellularAutomata.Rule30GateTrap (trapDfaStep trapDfaWords)

private theorem tagged (a b : List (List Bool)) (ha : a.Nodup) (hb : b.Nodup) :
    (a.map (false::·) ++ b.map (true::·)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.Pairwise.map _ (fun _ _ ne eq => ne (List.cons.inj eq).2) ha,
    List.Pairwise.map _ (fun _ _ ne eq => ne (List.cons.inj eq).2) hb,?_⟩
  intro x hx y hy eq
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  cases eq

theorem original_nodup (n q : Nat) : (trapDfaWords q n).Nodup := by
  induction n generalizing q with
  | zero => simp [trapDfaWords]
  | succ n ih =>
    let child := fun b => ((trapDfaStep q b).map (fun r => trapDfaWords r n)).getD []
    have all (b : Bool) : (child b).Nodup := by
      cases h : trapDfaStep q b with
      | none => simp [child,h]
      | some r => simpa [child,h] using ih r
    have same : trapDfaWords q (n+1)=(child false).map (false::·)++(child true).map (true::·) := by
      cases a : trapDfaStep q false <;> cases b : trapDfaStep q true <;> simp [trapDfaWords,child,a,b]
    rw [same]
    exact tagged _ _ (all false) (all true)

#print axioms original_nodup
end W51.SponsorTrapDistinct
