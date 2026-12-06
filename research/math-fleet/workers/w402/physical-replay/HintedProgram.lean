import EndpointInstantiation
import EndpointHints

/-! The growth checker may exclude neighbors using only its selected simple paths. -/

namespace W402.GrowthProgram
open SimpleGraph W402.EndpointCapacity W402.EndpointMasks

def hintedAllow (minimal : Bool) (bank : Nat → PathEntry)
    (hints : Board → Nat → List Nat) (g : Board) (x : Nat) : Nat → Bool :=
  allowedAt (matrixRow g) (saturatedAt g.size (matrixRow g) minimal) x
    (blockedBy bank (hints g x) g.bits x)

theorem hinted_rules {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} {minimal : Bool} (w : World G a b minimal)
    (bank : Nat → PathEntry) (hints : Board → Nat → List Nat)
    (checked : ∀ g x i, i ∈ hints g x → ∃ tail, (bank i).checked 22 tail = true) :
    RealizationRules 21 minimal (hintedAllow minimal bank hints)
      (fun g => Nonempty (Placement G.Adj a b g)) := by
  apply world_rules_for w
  intro g p x y edge
  let labels : Fin g.size ↪ V :=
    ⟨fun i => p.name i.val, fun i j same => Fin.ext (p.injective _ _ i.isLt j.isLt same)⟩
  apply allowedAt_of_open G labels (matrixRow g) (saturatedAt g.size (matrixRow g) minimal) x y
    (fun z sy adj => saturation_covers w p y sy z adj) _ _ edge
  cases h : (blockedBy bank (hints g x.val) g.bits x.val).testBit y.val with
  | false => rfl
  | true => exact (path_hints_exclude G p bank (hints g x.val) (checked g x.val)
      x.isLt y.isLt h w.free edge).elim

theorem checked_hinted_board_impossible {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} {minimal : Bool} (w : World G a b minimal)
    (bank : Nat → PathEntry) (hints : Board → Nat → List Nat)
    (verified : ∀ g x i, i ∈ hints g x → ∃ tail, (bank i).checked 22 tail = true)
    (program : Nat → Instruction) (fuel : Nat) (g : Board) (pc : Nat)
    (checked : check 21 minimal (hintedAllow minimal bank hints) program fuel g pc = true) :
    ¬ Nonempty (Placement G.Adj a b g) :=
  check_sound _ _ _ _ _ (hinted_rules w bank hints verified) _ _ _ checked

end W402.GrowthProgram

#print axioms W402.GrowthProgram.hinted_rules
#print axioms W402.GrowthProgram.checked_hinted_board_impossible
