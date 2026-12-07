import PackedBoard
import CachedNeighbors

namespace W402.LongestPath
open SimpleGraph

inductive BoardEdit where
  | confirm
  | old (v : Nat)
  | fresh
deriving DecidableEq

def BoardEdit.choices (size : Nat) (mark extra : Bool) (keep : Nat → Bool) : List BoardEdit :=
  (if mark then [.confirm] else []) ++
    (((List.range size).filter keep).map .old ++ (if extra then [.fresh] else []))

def BoardEdit.diagram (d : Diagram) (u : Nat) : BoardEdit → Diagram
  | .confirm => d.confirmTwo u
  | .old v => d.addOld u v
  | .fresh => d.addFresh u

def BoardEdit.packed (b : PackedBoard) (u : Nat) : BoardEdit → PackedBoard
  | .confirm => b.confirmTwo u
  | .old v => b.addOld u v
  | .fresh => b.addFresh u

theorem BoardEdit.choices_diagram (d : Diagram) (u : Nat) (m f : Bool) (keep : Nat → Bool) :
    ((choices d.size m f keep).map (diagram d u)) = d.children u m f keep := by
  cases m <;> cases f <;> simp [choices, diagram, Diagram.children, List.map_map, Function.comp_def]

private theorem old_inside (size : Nat) (m f : Bool) (k : Nat → Bool) (v : Nat)
    (h : BoardEdit.old v ∈ BoardEdit.choices size m f k) : v < size := by
  rcases List.mem_append.mp h with head | rest
  · cases m <;> simp_all
  · rcases List.mem_append.mp rest with old | last
    · obtain ⟨j, good, same⟩ := List.mem_map.mp old
      cases same
      exact List.mem_range.mp (List.mem_filter.mp good).1
    · cases f <;> simp_all

private theorem fresh_enabled (size : Nat) (m f : Bool) (k : Nat → Bool)
    (h : BoardEdit.fresh ∈ BoardEdit.choices size m f k) : f = true := by
  cases f with
  | true => rfl
  | false =>
    rcases List.mem_append.mp h with head | rest
    · cases m <;> simp_all
    · rcases List.mem_append.mp rest with old | last
      · obtain ⟨j,_,same⟩ := List.mem_map.mp old
        cases same
      · simp at last

def PackedBoard.choices (b : PackedBoard) (order : Nat) (u : Fin b.size)
    (fronts : Nat → List (List Nat)) : List BoardEdit :=
  let d := b.diagram
  let flag := fun j => d.exposed order j (fronts j)
  let keep := d.cachedSurvivors order u flag
  BoardEdit.choices b.size (d.markTest u) (decide (b.size < 21 ∧ flag u.val = false)) (fun j => keep.testBit j)

def PackedBoard.children (b : PackedBoard) (order : Nat) (u : Fin b.size)
    (fronts : Nat → List (List Nat)) : List PackedBoard :=
  (b.choices order u fronts).map (BoardEdit.packed b u.val)

theorem PackedBoard.original_children (b : PackedBoard) (order : Nat) (u : Fin b.size)
    (fronts : Nat → List (List Nat)) :
    (b.choices order u fronts).map (BoardEdit.diagram b.diagram u.val) = b.diagram.expansion order u fronts := by
  unfold PackedBoard.choices
  rw [BoardEdit.choices_diagram, ← Diagram.cachedExpansion_eq]

theorem PackedBoard.covers {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : PackedBoard) (real : b.diagram.Real G.Adj G.degree)
    (order : Nat) (u : Fin b.size) (fronts : Nat → List (List Nat))
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ order)
    (floor : 2 ≤ G.degree (real.name u)) (short : (b.diagram.knownRow u).card < 3)
    (cap : Fintype.card V ≤ 21) (unmarked : b.diagram.marked u.val = false)
    (a c : V) (exceptions : ∀ v, G.degree v=2 → v=a ∨ v=c)
    (separated : ∀ x y, G.degree x=2 → G.degree y=2 → ¬ G.Adj x y)
    (near : ∀ x y, G.degree x=2 → G.Adj x y → G.degree y≤3)
    (independent : ∀ x y, 4≤G.degree x → 4≤G.degree y → ¬G.Adj x y)
    (free : ∀ e : Nat, 2≤e → ¬ cycleGraph (2^e) ⊑ G) :
    ∃ child ∈ b.children order u fronts, Nonempty (child.diagram.Real G.Adj G.degree) := by
  obtain ⟨d,member,⟨placed⟩⟩ := Diagram.expansion_covers G real order u fronts maximal
    floor short cap unmarked a c exceptions separated near independent free
  rw [← b.original_children order u fronts] at member
  obtain ⟨edit,ok,rfl⟩ := List.mem_map.mp member
  refine ⟨BoardEdit.packed b u.val edit, List.mem_map.mpr ⟨edit,ok,rfl⟩, ?_⟩
  have size : b.size ≤ 21 := by
    have small := Fintype.card_le_of_injective real.name real.name.injective
    rw [Fintype.card_fin] at small
    exact small.trans cap
  cases edit with
  | confirm => exact b.real_confirm u.val placed
  | old v =>
    have within : v < b.size := old_inside _ _ _ _ _ ok
    exact b.real_old size u ⟨v,within⟩ placed
  | fresh =>
    have enabled := fresh_enabled _ _ _ _ ok
    have room : b.size < 21 := (of_decide_eq_true enabled).1
    exact b.real_fresh room u placed

end W402.LongestPath

#print axioms W402.LongestPath.BoardEdit.choices_diagram
#print axioms W402.LongestPath.PackedBoard.original_children
#print axioms W402.LongestPath.PackedBoard.covers
