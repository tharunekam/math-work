import FixedPathMemo
import FixedStream
import NumericGeometry

namespace W402.LongestPath.Fixed
open W402.LongestPath.Adaptive (SmallGraph imageWord selectPath absolutePath front)

def fromBoard (d : PackedBoard) : SmallGraph :=
  let rows := (List.range d.size).map fun i => (d.edges >>> (22*i)) % 4194304
  ⟨rows, d.marks⟩

def Packet.read (p : Packet) (order : Nat) : Read := fun d position offset =>
  match p.step position offset with
  | (.copy earlier code, after) =>
    some (.reference earlier (fun previous current =>
      if code = 0 then id else if code = 1 then (fun i => if i < order then order-1-i else i)
      else digit 5 (imageWord (fromBoard previous) (fromBoard current) order code)), after)
  | (.pivot u routes, after) =>
    let g := fromBoard d
    let base := List.range order
    let paths := routes.map fun r => if u < order then selectPath g u 128 r base else absolutePath g 128 r base
    some (.pivot u (fun v => if u < order ∧ v ≠ u then [] else paths.flatMap (front v)), after)

def Packet.visit (p : Packet) (order : Nat) :=
  (program order 8 p.destination (p.read order)).visit 128 (PackedBoard.pack (pathDiagram order)) ⟨0, 0, .empty⟩

theorem Packet.exists_of_visit (p : Packet) (order : Nat) (checked : (p.visit order).isSome = true) :
    ∃ out, (program order 8 p.destination (p.read order)).visit 128 (PackedBoard.pack (pathDiagram order))
      ⟨0,0,.empty⟩ = some out := by
  change ∃ out, p.visit order = some out
  cases run : p.visit order with
  | none => simp [run] at checked
  | some state => exact ⟨state, rfl⟩

end W402.LongestPath.Fixed

#print axioms W402.LongestPath.Fixed.Packet.exists_of_visit
