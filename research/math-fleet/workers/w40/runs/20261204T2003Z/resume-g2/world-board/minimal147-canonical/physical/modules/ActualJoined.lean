import ActualRows0
import ActualRows1
import ActualRows2
import ActualRows3
import ActualRows4
import ActualRows5
import ActualRows6
import ActualRows7
import ActualRows8
import ActualRows9
import ActualRows10
import ActualRows11
import ActualRows12
import ActualRows13
import ActualRows14

/-! Canonical Erdős 107 proof component ActualJoined. -/
namespace W40FullCover
open W40Coloring W40Reflection W40PairData W40FullPairs
private theorem joinAll {p : Nat → Bool} {a b : List Nat} (x : a.all p = true) (y : b.all p = true) : (a++b).all p = true := by rw [List.all_append,x,y]; rfl
theorem gAll : nodes.all genuine = true := (joinAll (joinAll (joinAll g0.down (joinAll g1.down g2.down)) (joinAll (joinAll g3.down g4.down) (joinAll g5.down g6.down))) (joinAll (joinAll (joinAll g7.down g8.down) (joinAll g9.down g10.down)) (joinAll (joinAll g11.down g12.down) (joinAll g13.down g14.down))))
theorem fAll : nodes.all rowFast = true := (joinAll (joinAll (joinAll f0.down (joinAll f1.down f2.down)) (joinAll (joinAll f3.down f4.down) (joinAll f5.down f6.down))) (joinAll (joinAll (joinAll f7.down f8.down) (joinAll f9.down f10.down)) (joinAll (joinAll f11.down f12.down) (joinAll f13.down f14.down))))
theorem all_ruled : (nodes.all fun n => nodes.all (ruled n)) = true := by
  apply List.all_eq_true.mpr
  intro n hn
  apply List.all_eq_true.mpr
  intro m hm
  exact fast_sound (List.all_eq_true.mp gAll n hn) (List.all_eq_true.mp gAll m hm)
    (List.all_eq_true.mp (List.all_eq_true.mp fAll n hn) m hm)
theorem cover (passes : Passed) (h : Coloring) : Target h := by
  have emptyHolds (g : Coloring) : Holds g [] := by intro e he; cases he
  rcases classify h Target tree [] emptyTree (emptyHolds h) with yes | ⟨p,hp,sp⟩
  · exact yes
  rcases classify (mirror h) Target tree [] emptyTree (emptyHolds _) with yes | ⟨q,hq,sq⟩
  · exact target_mirror h yes
  rw [paths.down] at hp hq
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hp
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hq
  have r := List.all_eq_true.mp (List.all_eq_true.mp all_ruled n hn) m hm
  rcases Bool.or_eq_true_iff.mp r with bad | good
  · exact False.elim (exclude sp sq bad)
  · exact matched_target good passes sp sq

end W40FullCover

#print axioms W40FullCover.cover
