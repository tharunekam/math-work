import WireStream
import GroundInput

namespace W402.LongestPath.Stream

def Packet.read (p : Packet) (order : Nat) : Read := fun position offset =>
  match p.step position offset with
  | (.copy earlier id, after) =>
    some (.reference earlier (Ground.digit 5 (p.row order id)), after)
  | (.pivot u ids, after) =>
    some (.pivot u (fun endpoint => if u < order ∧ endpoint ≠ u then [] else
      ids.flatMap fun id => Ground.endpointFronts order endpoint (p.row order id)), after)

def Packet.visit (p : Packet) (order : Nat) :=
  (program order 16 (fun _ => true) (p.read order)).visit 128 (pathDiagram order) ⟨0,0,.empty⟩

theorem Packet.exists_of_visit (p : Packet) (order : Nat) (checked : (p.visit order).isSome = true) :
    ∃ out, (program order 16 (fun _ => true) (p.read order)).visit 128 (pathDiagram order)
      ⟨0,0,.empty⟩ = some out := by
  change ∃ out, p.visit order = some out
  cases run : p.visit order with
  | none => simp [run] at checked
  | some state => exact ⟨state, rfl⟩

end W402.LongestPath.Stream

#print axioms W402.LongestPath.Stream.Packet.exists_of_visit
