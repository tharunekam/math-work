import Init

namespace W402.GrowthProgram

structure Board where
  size : Nat
  bits : Nat

def adjacent (board : Board) (x y : Nat) : Bool :=
  board.bits.testBit (22*x+y)

structure Placement {V : Type u} (edge : V → V → Prop) (a b : V) (board : Board) where
  name : Nat → V
  injective : ∀ i j, i < board.size → j < board.size → name i = name j → i=j
  first : name 0 = a
  second : name 1 = b
  large : 2 ≤ board.size
  small : board.size ≤ 21
  holds : ∀ u v, u < 22 → v < 22 → adjacent board u v = true →
    u < board.size ∧ v < board.size ∧ edge (name u) (name v)

end W402.GrowthProgram

/-! Positive embeddings may exchange the two marked vertices if the graph hypotheses are symmetric in them. -/
namespace W402.GrowthProgram

def copyShape (small large : Board) (image : Nat → Nat) : Bool :=
  decide (2 ≤ small.size ∧ small.size ≤ large.size ∧
    (∀ i : Fin 22, i.val < small.size → image i.val < large.size) ∧
    (∀ i j : Fin 22, i.val < small.size → j.val < small.size →
      image i.val = image j.val → i.val = j.val) ∧
    (∀ i j : Fin 22, adjacent small i.val j.val = true →
      i.val < small.size ∧ j.val < small.size ∧ adjacent large (image i.val) (image j.val) = true))

def validEither (small large : Board) (image : Nat → Nat) : Bool :=
  copyShape small large image &&
    decide ((image 0 = 0 ∧ image 1 = 1) ∨ (image 0 = 1 ∧ image 1 = 0))

def Placement.ofShape {V : Type u} {edge : V → V → Prop} {a b : V} {small large : Board}
    (p : Placement edge a b large) (image : Nat → Nat) (ok : copyShape small large image = true) :
    Placement edge (p.name (image 0)) (p.name (image 1)) small := by
  obtain ⟨two, order, inside, injection, edges⟩ := of_decide_eq_true ok
  have cap := Nat.le_trans order p.small
  refine ⟨fun i => p.name (image i), ?_, rfl, rfl, two, cap, ?_⟩
  · intro i j hi hj same
    let ii : Fin 22 := ⟨i, by omega⟩
    let jj : Fin 22 := ⟨j, by omega⟩
    exact injection ii jj hi hj (p.injective _ _ (inside ii hi) (inside jj hj) same)
  · intro i j hi hj bit
    let ii : Fin 22 := ⟨i, hi⟩
    let jj : Fin 22 := ⟨j, hj⟩
    obtain ⟨smallI, smallJ, known⟩ := edges ii jj bit
    have boundI := inside ii smallI
    have boundJ := inside jj smallJ
    have bounded := p.small
    exact ⟨smallI, smallJ, (p.holds (image i) (image j) (by
      change image i < large.size at boundI
      omega) (by
      change image j < large.size at boundJ
      omega) known).2.2⟩

theorem Placement.eitherCopy {V : Type u} {edge : V → V → Prop} {a b : V} {small large : Board}
    (p : Placement edge a b large) (image : Nat → Nat) (ok : validEither small large image = true) :
    Nonempty (Placement edge a b small) ∨ Nonempty (Placement edge b a small) := by
  obtain ⟨shape, oriented⟩ := Bool.and_eq_true_iff.mp ok
  have placed := p.ofShape image shape
  rcases of_decide_eq_true oriented with same | flipped
  · left
    have mark0 := (congrArg p.name same.1).trans p.first
    have mark1 := (congrArg p.name same.2).trans p.second
    exact ⟨by simpa only [mark0, mark1] using placed⟩
  · right
    have mark0 := (congrArg p.name flipped.1).trans p.second
    have mark1 := (congrArg p.name flipped.2).trans p.first
    exact ⟨by simpa only [mark0, mark1] using placed⟩

end W402.GrowthProgram

#print axioms W402.GrowthProgram.Placement.ofShape
#print axioms W402.GrowthProgram.Placement.eitherCopy
