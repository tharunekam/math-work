import PositiveGramPacket
import RealRootCoverCore

namespace Erdos132.GramRootCoupling
open Erdos132.ReflectedSparse
open Erdos132.PositiveGramPacket (hue)

def horner (v : Poly) : List Int → Poly
  | [] => []
  | c::p => add (constant c) (mul v (horner v p))

def links (first : Nat) : List (Nat × Poly) → List (List Int) → Bool
  | [], [] => true
  | t::ts, f::fs =>
    isZero (sub t.2 (horner (hue first) f)) && links (first+1) ts fs
  | _, _ => false

def linked (g : PositiveGramPacket.Packet) (r : RealRootCover.Packet) : Bool :=
  links 1 g.goals r.inputs

end Erdos132.GramRootCoupling
