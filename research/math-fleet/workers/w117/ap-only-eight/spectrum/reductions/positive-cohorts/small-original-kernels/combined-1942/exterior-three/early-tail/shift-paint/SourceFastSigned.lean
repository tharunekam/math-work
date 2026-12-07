import OriginalBridge
import FastSigned

namespace W117FastSigned
open W117ShiftPaint W117FastOriginal

theorem original_guard (g : Guard) (bound : ∀ a ∈ g, a.1 < 278)
    (cuts : List State) (tape : List Nat)
    (go : cutVisit cuts 20 (seed g) tape = some [])
    (f : Nat → Bool) (h : Green17Bridge.counterexampleCNF.eval f=true)
    (hc : AllBad (GreenHitting.extend f) cuts) : ¬ Satisfies f g := by
  let e := GreenHitting.extend f
  have hn : NoTriple e := GreenHitting.noTriple_of_cnf h
  have prev := GreenHitting.edges_of_cnf h
  have hp : HasEdges e := ⟨prev.long,prev.tail⟩
  have hi := GreenHitting.initial_of_cnf h
  have red278 : e 278=true := by simp [e,GreenHitting.extend]
  have b276 : e 276=false := hi.2 _ (by decide)
  have b277 : e 277=false := hi.2 _ (by decide)
  intro valid
  apply unsat_guard g cuts tape go hn hp hc red278 b276 b277
  intro a ha
  simpa only [e,GreenHitting.extend,if_pos (bound a ha)] using valid a ha

end W117FastSigned

#print axioms W117FastSigned.original_guard
