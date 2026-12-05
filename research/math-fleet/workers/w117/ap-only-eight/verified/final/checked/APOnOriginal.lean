import APTrue
import APFromModel
import NegativeClause

namespace GreenAPWindow

theorem originalModel_all46 (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true) :
    AllExcluded f placements :=
  all46 (model_APs f hf).1 (model_APs f hf).2

theorem originalModel_placement_excluded (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true)
    {cells : List Nat} (hm : cells ∈ placements) : ¬ ∀ x ∈ cells, f x = true :=
  excluded_member (originalModel_all46 f hf) hm

theorem originalModel_signed_clause (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true)
    {cells : List Nat} (hm : cells ∈ placements) :
    Green17Bridge.CNF.Clause.eval f (cells.map (fun x => (x,false))) = true :=
  W117Learned.negativeClause cells f (originalModel_placement_excluded f hf hm)

end GreenAPWindow
#print axioms GreenAPWindow.originalModel_all46
#print axioms GreenAPWindow.originalModel_placement_excluded
#print axioms GreenAPWindow.originalModel_signed_clause
