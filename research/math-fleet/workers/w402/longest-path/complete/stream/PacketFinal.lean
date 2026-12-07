import PathFinal
import Packet03
import Packet04
import Packet05
import Packet06
import Packet07
import Packet08
import Packet09
import Packet10
import Packet11
import Packet12
import Packet13
import Packet14
import Packet15
import Packet16
import Packet17
import Packet18
import Packet19
import Packet20
import Packet21

namespace W402.LongestPath
open SimpleGraph

private def archive : Nat → Stream.Packet
  | 3 => Stream.P03.packet
  | 4 => Stream.P04.packet
  | 5 => Stream.P05.packet
  | 6 => Stream.P06.packet
  | 7 => Stream.P07.packet
  | 8 => Stream.P08.packet
  | 9 => Stream.P09.packet
  | 10 => Stream.P10.packet
  | 11 => Stream.P11.packet
  | 12 => Stream.P12.packet
  | 13 => Stream.P13.packet
  | 14 => Stream.P14.packet
  | 15 => Stream.P15.packet
  | 16 => Stream.P16.packet
  | 17 => Stream.P17.packet
  | 18 => Stream.P18.packet
  | 19 => Stream.P19.packet
  | 20 => Stream.P20.packet
  | 21 => Stream.P21.packet
  | _ => Stream.P03.packet

private theorem checked_archive (order : Nat) (lower : 3 ≤ order) (upper : order ≤ 21) :
    ((archive order).visit order).isSome = true := by
  interval_cases order
  · exact Stream.P03.checked
  · exact Stream.P04.checked
  · exact Stream.P05.checked
  · exact Stream.P06.checked
  · exact Stream.P07.checked
  · exact Stream.P08.checked
  · exact Stream.P09.checked
  · exact Stream.P10.checked
  · exact Stream.P11.checked
  · exact Stream.P12.checked
  · exact Stream.P13.checked
  · exact Stream.P14.checked
  · exact Stream.P15.checked
  · exact Stream.P16.checked
  · exact Stream.P17.checked
  · exact Stream.P18.checked
  · exact Stream.P19.checked
  · exact Stream.P20.checked
  · exact Stream.P21.checked

theorem bounded_two_defects : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V),
    3 ≤ Fintype.card V → Fintype.card V ≤ 21 → M.card ≤ 2 →
    (∀ v, 2 ≤ G.degree v) → (∀ v ∉ M, 3 ≤ G.degree v) →
    ∃ exponent : Nat, 2 ≤ exponent ∧ cycleGraph (2^exponent) ⊑ G := by
  apply bounded_two_defects_of_wire 16 128 (fun _ _ => true) (fun order => (archive order).read order)
  intro order lower upper
  exact Stream.Packet.exists_of_visit (archive order) order (checked_archive order lower upper)

end W402.LongestPath

#print axioms W402.LongestPath.bounded_two_defects
