import APPlacements
import APFromModel
import NegativeClause

namespace GreenAPWindow

theorem originalModel_all46_given (k : TemplateExcluded) (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true) : AllExcluded f placements :=
  all46_given_template k (model_APs f hf).1 (model_APs f hf).2

theorem originalModel_signed_given (k : TemplateExcluded) (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true)
    {cells : List Nat} (hm : cells ∈ placements) :
    Green17Bridge.CNF.Clause.eval f (cells.map (fun x => (x,false))) = true :=
  W117Learned.negativeClause cells f (excluded_member (originalModel_all46_given k f hf) hm)

def freshPlacements : List (List Nat) :=
  placements.filter (fun xs => xs != [165,169,190,203,204,229,248,261])

theorem placements_count : placements.length = 46 := by decide +kernel

theorem placements_distinct : placements.Nodup := by decide +kernel

theorem fresh_count : freshPlacements.length = 45 := by decide +kernel

def negativeRows (rs : List (List Nat)) : List (Green17Bridge.CNF.Clause Nat) :=
  rs.map (fun xs => xs.map (fun x => (x, false)))

def appendSelected (rs : List (List Nat)) : Green17Bridge.CNF Nat :=
  ⟨Green17Bridge.counterexampleCNF.clauses ++ (negativeRows rs).toArray⟩

theorem appendSelected_given (k : TemplateExcluded) (rs : List (List Nat)) (sub : ∀ xs ∈ rs, xs ∈ placements)
    (f : Nat → Bool) : (appendSelected rs).eval f = Green17Bridge.counterexampleCNF.eval f := by
  change (Green17Bridge.counterexampleCNF.clauses ++ (negativeRows rs).toArray).all _ = _
  rw [Array.all_append, List.all_toArray]
  change (Green17Bridge.counterexampleCNF.eval f && (negativeRows rs).all _) = _
  cases he : Green17Bridge.counterexampleCNF.eval f with
  | false => rfl
  | true =>
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hc
    exact originalModel_signed_given k f he (sub xs hxs)

theorem appendFresh45_given (k : TemplateExcluded) (f : Nat → Bool) :
    (appendSelected freshPlacements).eval f = Green17Bridge.counterexampleCNF.eval f :=
  appendSelected_given k freshPlacements (fun _ hm => (List.mem_filter.mp hm).1) f

theorem appendAll46_given (k : TemplateExcluded) (f : Nat → Bool) :
    (appendSelected placements).eval f = Green17Bridge.counterexampleCNF.eval f :=
  appendSelected_given k placements (fun _ h => h) f

theorem original_unsat_of_fresh45_given (k : TemplateExcluded) (h : (appendSelected freshPlacements).Unsat) :
    Green17Bridge.counterexampleCNF.Unsat :=
  fun f => (appendFresh45_given k f) ▸ h f

end GreenAPWindow
#print axioms GreenAPWindow.placements_distinct
#print axioms GreenAPWindow.fresh_count
#print axioms GreenAPWindow.originalModel_signed_given
#print axioms GreenAPWindow.appendFresh45_given
#print axioms GreenAPWindow.appendAll46_given
#print axioms GreenAPWindow.original_unsat_of_fresh45_given
