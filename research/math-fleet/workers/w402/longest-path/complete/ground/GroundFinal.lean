import PathFinal
import Ground03
import Ground04
import Ground05
import Ground06
import Ground07
import Ground08
import Ground09
import Ground10
import Ground11
import Ground12
import Ground13
import Ground14
import Ground15
import Ground16
import Ground17
import Ground18
import Ground19
import Ground20
import Ground21

namespace W402.LongestPath
open SimpleGraph

private def groundInput : Nat → Ground.Input
  | 3 => Ground03.input
  | 4 => Ground04.input
  | 5 => Ground05.input
  | 6 => Ground06.input
  | 7 => Ground07.input
  | 8 => Ground08.input
  | 9 => Ground09.input
  | 10 => Ground10.input
  | 11 => Ground11.input
  | 12 => Ground12.input
  | 13 => Ground13.input
  | 14 => Ground14.input
  | 15 => Ground15.input
  | 16 => Ground16.input
  | 17 => Ground17.input
  | 18 => Ground18.input
  | 19 => Ground19.input
  | 20 => Ground20.input
  | 21 => Ground21.input
  | _ => Ground03.input

private theorem instances (order : Nat) (lower : 3 ≤ order) (upper : order ≤ 21) :
    (Ground.run order (groundInput order)).isSome = true := by
  interval_cases order
  · exact Ground03.checked
  · exact Ground04.checked
  · exact Ground05.checked
  · exact Ground06.checked
  · exact Ground07.checked
  · exact Ground08.checked
  · exact Ground09.checked
  · exact Ground10.checked
  · exact Ground11.checked
  · exact Ground12.checked
  · exact Ground13.checked
  · exact Ground14.checked
  · exact Ground15.checked
  · exact Ground16.checked
  · exact Ground17.checked
  · exact Ground18.checked
  · exact Ground19.checked
  · exact Ground20.checked
  · exact Ground21.checked

theorem bounded_two_defects : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),
    3 ≤ Fintype.card V → Fintype.card V ≤ 21 → M.card ≤ 2 →
    (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →
    ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by
  apply bounded_two_defects_of_wire 16 128 (fun order => (groundInput order).retain)
    (fun order => Ground.read order (groundInput order))
  intro order lower upper
  exact Ground.exists_of_complete order (groundInput order) (instances order lower upper)

end W402.LongestPath

#print axioms W402.LongestPath.bounded_two_defects
