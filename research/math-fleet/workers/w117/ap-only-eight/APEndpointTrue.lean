import APEndpoint
import APStrengthen

namespace GreenAPEndpoint

theorem endpointTwo (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true) :
    GreenAPWindow.AllExcluded f placements :=
  endpointTwo_given GreenAPWindow.template_confirmed f hf

theorem signed (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true)
    {cells : List Nat} (hm : cells ∈ placements) :
    Green17Bridge.CNF.Clause.eval f (cells.map (fun x => (x,false))) = true :=
  signed_given GreenAPWindow.template_confirmed f hf hm


def fresh47 : List (List Nat) := GreenAPWindow.freshPlacements ++ placements

theorem fresh47_count : fresh47.length = 47 := by decide +kernel

theorem fresh47_distinct : fresh47.Nodup := by decide +kernel

theorem fresh47_signed (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true)
    {cells : List Nat} (hm : cells ∈ fresh47) :
    Green17Bridge.CNF.Clause.eval f (cells.map (fun x => (x,false))) = true := by
  cases List.mem_append.mp hm with
  | inl interior => exact GreenAPWindow.originalModel_signed_clause f hf (List.mem_filter.mp interior).1
  | inr boundary => exact signed f hf boundary

theorem appendFresh47_eval (f : Nat → Bool) :
    (GreenAPWindow.appendSelected fresh47).eval f = Green17Bridge.counterexampleCNF.eval f := by
  change (Green17Bridge.counterexampleCNF.clauses ++ (GreenAPWindow.negativeRows fresh47).toArray).all _ = _
  rw [Array.all_append, List.all_toArray]
  change (Green17Bridge.counterexampleCNF.eval f && (GreenAPWindow.negativeRows fresh47).all _) = _
  cases he : Green17Bridge.counterexampleCNF.eval f with
  | false => rfl
  | true =>
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hc
    exact fresh47_signed f he hxs

theorem original_unsat_of_fresh47 (h : (GreenAPWindow.appendSelected fresh47).Unsat) :
    Green17Bridge.counterexampleCNF.Unsat :=
  fun f => (appendFresh47_eval f) ▸ h f

end GreenAPEndpoint
#print axioms GreenAPEndpoint.endpointTwo
#print axioms GreenAPEndpoint.signed
#print axioms GreenAPEndpoint.fresh47_distinct
#print axioms GreenAPEndpoint.appendFresh47_eval
#print axioms GreenAPEndpoint.original_unsat_of_fresh47
