import APEndpoint
import APTrue

namespace GreenAPEndpoint

theorem endpointTwo (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true) :
    GreenAPWindow.AllExcluded f placements :=
  endpointTwo_given GreenAPWindow.template_confirmed f hf

theorem signed (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true)
    {cells : List Nat} (hm : cells ∈ placements) :
    Green17Bridge.CNF.Clause.eval f (cells.map (fun x => (x,false))) = true :=
  signed_given GreenAPWindow.template_confirmed f hf hm

end GreenAPEndpoint
#print axioms GreenAPEndpoint.endpointTwo
#print axioms GreenAPEndpoint.signed
