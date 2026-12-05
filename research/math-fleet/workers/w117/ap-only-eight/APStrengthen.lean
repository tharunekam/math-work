import APOnOriginal

namespace GreenAPWindow

def freshPlacements : List (List Nat) :=
  placements.filter (fun xs => xs != [165,169,190,203,204,229,248,261])

theorem placements_count : placements.length = 46 := by decide +kernel

theorem placements_distinct : placements.Nodup := by decide +kernel

theorem fresh_count : freshPlacements.length = 45 := by decide +kernel

def negativeRows (rs : List (List Nat)) : List (Green17Bridge.CNF.Clause Nat) :=
  rs.map (fun xs => xs.map (fun x => (x, false)))

def appendSelected (rs : List (List Nat)) : Green17Bridge.CNF Nat :=
  ⟨Green17Bridge.counterexampleCNF.clauses ++ (negativeRows rs).toArray⟩

theorem appendSelected_eval (rs : List (List Nat)) (sub : ∀ xs ∈ rs, xs ∈ placements)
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
    exact originalModel_signed_clause f he (sub xs hxs)

theorem appendFresh45_eval (f : Nat → Bool) :
    (appendSelected freshPlacements).eval f = Green17Bridge.counterexampleCNF.eval f :=
  appendSelected_eval freshPlacements (fun _ hm => (List.mem_filter.mp hm).1) f

theorem appendAll46_eval (f : Nat → Bool) :
    (appendSelected placements).eval f = Green17Bridge.counterexampleCNF.eval f :=
  appendSelected_eval placements (fun _ h => h) f

theorem original_unsat_of_fresh45 (h : (appendSelected freshPlacements).Unsat) :
    Green17Bridge.counterexampleCNF.Unsat :=
  fun f => (appendFresh45_eval f) ▸ h f

end GreenAPWindow
#print axioms GreenAPWindow.fresh_count
#print axioms GreenAPWindow.placements_distinct
#print axioms GreenAPWindow.appendFresh45_eval
#print axioms GreenAPWindow.appendAll46_eval
#print axioms GreenAPWindow.original_unsat_of_fresh45
