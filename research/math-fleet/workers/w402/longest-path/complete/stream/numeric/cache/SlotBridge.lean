import SlotPathMemo
import SlotStream
import NumericGeometry

namespace W402.LongestPath.Slot
open W402.LongestPath.Adaptive (SmallGraph imageWord selectPath absolutePath front)

def fromDiagram (d : Diagram) : SmallGraph :=
  let xs := List.range d.size
  let rows := xs.map fun u => xs.foldl (fun acc j => if d.edge u j then acc ||| 2^j else acc) 0
  let marks := xs.foldl (fun acc j => if d.marked j then acc ||| 2^j else acc) 0
  ⟨rows, marks⟩

def Packet.read (p : Packet) (order : Nat) : Read := fun d position offset =>
  match p.step position offset with
  | (.copy earlier code, after) =>
    some (.reference earlier (fun previous current =>
      if code = 0 then id else if code = 1 then (fun i => if i < order then order-1-i else i)
      else digit 5 (imageWord (fromDiagram previous) (fromDiagram current) order code)), after)
  | (.pivot u routes, after) =>
    let g := fromDiagram d
    let base := List.range order
    let paths := routes.map fun r => if u < order then selectPath g u 128 r base else absolutePath g 128 r base
    some (.pivot u (fun v => if u < order ∧ v ≠ u then [] else paths.flatMap (front v)), after)

def Packet.visit (p : Packet) (order : Nat) :=
  (program order 8 p.destination (p.read order)).visit 128 (pathDiagram order) ⟨0, 0, .empty⟩

theorem Packet.exists_of_visit (p : Packet) (order : Nat) (checked : (p.visit order).isSome = true) :
    ∃ out, (program order 8 p.destination (p.read order)).visit 128 (pathDiagram order)
      ⟨0,0,.empty⟩ = some out := by
  change ∃ out, p.visit order = some out
  cases run : p.visit order with
  | none => simp [run] at checked
  | some state => exact ⟨state, rfl⟩

end W402.LongestPath.Slot

#print axioms W402.LongestPath.Slot.Packet.exists_of_visit
