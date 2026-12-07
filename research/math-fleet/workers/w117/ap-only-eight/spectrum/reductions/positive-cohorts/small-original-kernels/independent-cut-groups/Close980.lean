import CanonicalCase980Choice227Original
import CanonicalCase980Choice228Original
import RelativeCore
import HistoricalRUPBase

namespace W117Original980
open Green17Bridge Green17Bridge.Historical W117HistoricalRUP W117Relative
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem sat_of_eval {f : Nat → Bool} {c : List (Literal Nat)} (h : c.eval f = true) : Sat f c := by
  obtain ⟨l, hl, hv⟩ := List.any_eq_true.mp h
  exact ⟨l, hl, beq_iff_eq.mp hv⟩

private theorem sat_of_exclusion (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (g : List (Literal Nat)) (h : ExcludesCube counterexampleCNF g) : Sat f (g.map flip) := by
  classical
  by_contra missing
  apply h f hf
  intro l hl
  obtain ⟨i,b⟩ := l
  have hm : flip (i,b) ∈ g.map flip := List.mem_map.mpr ⟨(i,b), hl, rfl⟩
  have hno : ¬ Atom f (flip (i,b)) := fun hh => missing ⟨_,hm,hh⟩
  cases hv : f i <;> cases b <;> simp_all [Atom, flip]

def guard : List (Literal Nat) := [(261,true),(248,true),(229,false),(232,false),(238,false),(241,false),(247,false),(250,false),(253,false),(259,true),(205,false),(214,false),(208,true),(231,false),(230,false),(233,false),(234,false),(239,false),(242,true)]

theorem original : ExcludesCube counterexampleCNF guard := by
  intro f hf matches
  have h3416 : Sat f [(235,false),(248,false),(261,false)] :=
    sat_of_eval (originModels f hf (.red 235 13) (by decide))
  have h2908 : Sat f [(237,false),(248,false),(259,false)] :=
    sat_of_eval (originModels f hf (.red 237 11) (by decide))
  have h21479 : Sat f [(240,false),(259,false)] :=
    sat_of_eval (originModels f hf (.pair 19) (by decide))
  have h5111 : Sat f [(208,false),(228,false),(248,false)] :=
    sat_of_eval (originModels f hf (.red 208 20) (by decide))
  have h1597 : Sat f [(236,false),(242,false),(248,false)] :=
    sat_of_eval (originModels f hf (.red 236 6) (by decide))
  have h4385 : Sat f [(208,false),(225,false),(242,false)] :=
    sat_of_eval (originModels f hf (.red 208 17) (by decide))
  have h21603 : Sat f [(261,false),(248,false),(229,true),(232,true),(238,true),(241,true),(247,true),(250,true),(253,true),(259,false),(205,true),(214,true),(208,false),(231,true),(230,true),(233,true),(239,true),(242,false),(226,false)] :=
    sat_of_exclusion f hf _ GreenHitting.CanonicalCase980Choice227.signedOriginal
  have h19408 : Sat f [(225,true),(226,true),(227,true),(228,true),(229,true),(230,true),(231,true),(232,true),(233,true),(234,true),(235,true),(236,true),(237,true),(238,true),(239,true),(240,true),(241,true)] :=
    sat_of_eval (originModels f hf (.blue 225 1) (by decide))
  have h21604 : Sat f [(261,false),(248,false),(229,true),(232,true),(238,true),(241,true),(247,true),(250,true),(253,true),(259,false),(205,true),(214,true),(208,false),(231,true),(230,true),(233,true),(234,true),(239,true),(242,false),(226,true),(227,false)] :=
    sat_of_exclusion f hf _ GreenHitting.CanonicalCase980Choice228.signedOriginal
  have conclusion : Sat f (negGuard guard) :=
    entail f (negGuard guard) [[(235,false),(248,false),(261,false)], [(237,false),(248,false),(259,false)], [(240,false),(259,false)], [(208,false),(228,false),(248,false)], [(236,false),(242,false),(248,false)], [(208,false),(225,false),(242,false)], [(261,false),(248,false),(229,true),(232,true),(238,true),(241,true),(247,true),(250,true),(253,true),(259,false),(205,true),(214,true),(208,false),(231,true),(230,true),(233,true),(239,true),(242,false),(226,false)], [(225,true),(226,true),(227,true),(228,true),(229,true),(230,true),(231,true),(232,true),(233,true),(234,true),(235,true),(236,true),(237,true),(238,true),(239,true),(240,true),(241,true)], [(261,false),(248,false),(229,true),(232,true),(238,true),(241,true),(247,true),(250,true),(253,true),(259,false),(205,true),(214,true),(208,false),(231,true),(230,true),(233,true),(234,true),(239,true),(242,false),(226,true),(227,false)]] (by decide +kernel) ⟨h3416, h2908, h21479, h5111, h1597, h4385, h21603, h19408, h21604, trivial⟩
  obtain ⟨l, hl, hv⟩ := conclusion
  apply blocked_of_negGuard f guard _ matches
  exact List.any_eq_true.mpr ⟨l,hl,beq_iff_eq.mpr hv⟩

theorem canonical : ExcludesCube counterexampleCNF ((historicalTree.guards [])[980]!) := by
  have cover : guard.all (fun l => ((historicalTree.guards [])[980]!).contains l) = true := by decide +kernel
  intro f hf matched
  apply original f hf
  intro l hl
  exact matched l (by simpa using List.all_eq_true.mp cover l hl)

end W117Original980
#print axioms W117Original980.original
#print axioms W117Original980.canonical
