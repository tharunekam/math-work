import ExactOriginalEight
import NegativeClause

namespace GreenHitting

def learnedEight : Green17Bridge.CNF.Clause Nat :=
  eightSeeds.map (fun i => (i, false))

theorem learnedEight_eq : learnedEight =
    [(261, false), (248, false), (229, false), (165, false),
     (190, false), (203, false), (204, false), (169, false)] := rfl

theorem learnedEight_eval (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true) :
    Green17Bridge.CNF.Clause.eval f learnedEight = true :=
  W117Learned.negativeClause eightSeeds f (eight_excluded f hf)

def augmentedEight : Green17Bridge.CNF Nat :=
  ⟨Green17Bridge.counterexampleCNF.clauses.push learnedEight⟩

theorem appendLearnedEight_eval (f : Nat → Bool) :
    augmentedEight.eval f = Green17Bridge.counterexampleCNF.eval f := by
  change (Green17Bridge.counterexampleCNF.clauses.push learnedEight).all _ = _
  rw [Array.all_push]
  change (Green17Bridge.counterexampleCNF.eval f && _) = _
  cases h : Green17Bridge.counterexampleCNF.eval f with
  | false => rfl
  | true => exact learnedEight_eval f h

theorem appendLearnedEight_sat_iff :
    (∃ f : Nat → Bool, augmentedEight.eval f = true) ↔
      ∃ f : Nat → Bool, Green17Bridge.counterexampleCNF.eval f = true := by
  simp only [appendLearnedEight_eval]

theorem appendLearnedEight_unsat_iff :
    augmentedEight.Unsat ↔ Green17Bridge.counterexampleCNF.Unsat := by
  unfold Green17Bridge.CNF.Unsat
  simp only [appendLearnedEight_eval]

theorem original_unsat_of_augmented (h : augmentedEight.Unsat) :
    Green17Bridge.counterexampleCNF.Unsat :=
  appendLearnedEight_unsat_iff.mp h

end GreenHitting
#print axioms GreenHitting.learnedEight_eval
#print axioms GreenHitting.appendLearnedEight_eval
#print axioms GreenHitting.appendLearnedEight_sat_iff
#print axioms GreenHitting.appendLearnedEight_unsat_iff
#print axioms GreenHitting.original_unsat_of_augmented
