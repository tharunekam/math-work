import PathExpansion
import SlotMemo

/-! Soundness of a finite longest-path wire whose backward references name only
finished subtrees in the original ordinary-kernel memo interpreter. -/
namespace W402.LongestPath.Slot
open SimpleGraph

inductive Instruction where
  | pivot (vertex : Nat) (fronts : Nat → List (List Nat))
  | reference (earlier : Nat) (image : Diagram → Diagram → Nat → Nat)

abbrev Read := Diagram → Nat → Nat → Option (Instruction × Nat)

def decode (order : Nat) (read : Read) (d : Diagram) (position offset : Nat) :
    Option (SlotMemo.Action Diagram (Diagram → Diagram → Nat → Nat) × Nat) :=
  match read d position offset with
  | none => none
  | some (.reference earlier image, after) => some (.reuse earlier image, after)
  | some (.pivot u fronts, after) =>
    if inside : u < d.size then
      if d.marked u = false ∧ (d.knownRow ⟨u, inside⟩).card < 3 then
        some (.split (d.expansion order ⟨u, inside⟩ fronts), after)
      else none
    else none

def program (order depth : Nat) (storeAt : Nat → Nat → Option Nat) (read : Read) : SlotMemo.Program Diagram (Diagram → Diagram → Nat → Nat) where
  depth := depth
  destination := storeAt
  decode := decode order read
  embeds := fun previous current image => previous.checkEmbedding current (image previous current)

theorem split_shape (order : Nat) (read : Read) (d : Diagram) (position offset after : Nat)
    (children : List Diagram) (found : decode order read d position offset = some (.split children, after)) :
    ∃ u : Fin d.size, ∃ fronts : Nat → List (List Nat),
      d.marked u.val = false ∧ (d.knownRow u).card < 3 ∧ children = d.expansion order u fronts := by
  cases data : read d position offset with
  | none => simp [decode, data] at found
  | some payload =>
    obtain ⟨instruction, next⟩ := payload
    cases instruction with
    | reference earlier image => simp [decode, data] at found
    | pivot label fronts =>
      by_cases inside : label < d.size
      · let u : Fin d.size := ⟨label, inside⟩
        by_cases good : d.marked label = false ∧ (d.knownRow u).card < 3
        · have pair : ((SlotMemo.Action.split (d.expansion order u fronts) : SlotMemo.Action Diagram (Diagram → Diagram → Nat → Nat)), next) =
              (SlotMemo.Action.split children, after) := Option.some.inj (by
              simpa only [decode, data, dif_pos inside, if_pos good] using found)
          have same : d.expansion order u fronts = children := by cases pair; rfl
          exact ⟨u, fronts, good.1, good.2, same.symm⟩
        · simp only [decode, data, dif_pos inside, if_neg good, reduceCtorEq] at found
      · simp [decode, data, inside] at found

structure Restrictions {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Prop where
  cap : Fintype.card V ≤ 21
  floor : ∀ v, 2 ≤ G.degree v
  exceptions : ∀ v, G.degree v = 2 → v = a ∨ v = b
  separated : ∀ x y, G.degree x = 2 → G.degree y = 2 → ¬ G.Adj x y
  near : ∀ x y, G.degree x = 2 → G.Adj x y → G.degree y ≤ 3
  independent : ∀ x y, 4 ≤ G.degree x → 4 ≤ G.degree y → ¬ G.Adj x y
  free : ∀ e : Nat, 2 ≤ e → ¬ cycleGraph (2^e) ⊑ G

theorem not_real_of_visit {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (rules : Restrictions G a b) (order depth : Nat) (storeAt : Nat → Nat → Option Nat) (read : Read)
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ order)
    (fuel : Nat) (root : Diagram) (out : SlotMemo.State Diagram)
    (checked : (program order depth storeAt read).visit fuel root ⟨0, 0, .empty⟩ = some out) :
    ¬ Nonempty (root.Real G.Adj G.degree) := by
  let prog := program order depth storeAt read
  let real := fun d : Diagram => Nonempty (d.Real G.Adj G.degree)
  have covers (d : Diagram) (pos off : Nat) (xs : List Diagram) (next : Nat)
      (found : prog.decode d pos off = some (.split xs, next)) (live : real d) : ∃ x ∈ xs, real x := by
    obtain ⟨u, fronts, unmarked, short, rfl⟩ := split_shape order read d pos off next xs found
    obtain ⟨placed⟩ := live
    exact Diagram.expansion_covers G placed order u fronts maximal (rules.floor _) short rules.cap
      unmarked a b rules.exceptions rules.separated rules.near rules.independent rules.free
  have transports (old current : Diagram) (image : Diagram → Diagram → Nat → Nat)
      (hit : prog.embeds old current image = true) (live : real current) : real old := by
    obtain ⟨placed⟩ := live
    exact Diagram.real_of_embedding (image old current) hit placed
  exact (prog.visit_sound real covers transports fuel root ⟨0, 0, .empty⟩ out
    (by trivial) checked).2

theorem contradiction_of_complete_wire {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (rules : Restrictions G a b) (depth fuel : Nat) (storeAt : Nat → Nat → Nat → Option Nat)
    (read : Nat → Read) (checked : ∀ order, 3 ≤ order → order ≤ 21 →
      ∃ out, (program order depth (storeAt order) (read order)).visit fuel (pathDiagram order)
        ⟨0, 0, .empty⟩ = some out) : False := by
  apply contradiction_of_checked_roots G a (rules.floor _) rules.cap
  intro order lower upper maximal
  obtain ⟨out, ok⟩ := checked order lower upper
  exact not_real_of_visit G rules order depth (storeAt order) (read order) maximal
    fuel (pathDiagram order) out ok

end W402.LongestPath.Slot

#print axioms W402.LongestPath.Slot.split_shape
#print axioms W402.LongestPath.Slot.not_real_of_visit
#print axioms W402.LongestPath.Slot.contradiction_of_complete_wire
