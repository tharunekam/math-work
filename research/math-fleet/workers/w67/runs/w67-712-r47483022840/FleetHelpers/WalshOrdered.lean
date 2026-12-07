prelude
import FleetHelpers.WalshOddCount
import FleetHelpers.ParityFourUniform

namespace FleetHelpers.WalshOrthogonality
open FleetHelpers.ParityFourUniform

/-- Within a fixed side pattern we list the row words first, then the column words. -/
structure Four (α : Type) where
  u : α
  v : α
  x : α
  y : α

def sortSides {α : Type} : Bool → Bool → Bool → Bool → Four α → Four α
  | false, false, false, false, q => ⟨q.u, q.v, q.x, q.y⟩
  | false, false, false, true, q => ⟨q.u, q.v, q.x, q.y⟩
  | false, false, true, false, q => ⟨q.u, q.v, q.y, q.x⟩
  | false, false, true, true, q => ⟨q.u, q.v, q.x, q.y⟩
  | false, true, false, false, q => ⟨q.u, q.x, q.y, q.v⟩
  | false, true, false, true, q => ⟨q.u, q.x, q.v, q.y⟩
  | false, true, true, false, q => ⟨q.u, q.y, q.v, q.x⟩
  | false, true, true, true, q => ⟨q.u, q.v, q.x, q.y⟩
  | true, false, false, false, q => ⟨q.v, q.x, q.y, q.u⟩
  | true, false, false, true, q => ⟨q.v, q.x, q.u, q.y⟩
  | true, false, true, false, q => ⟨q.v, q.y, q.u, q.x⟩
  | true, false, true, true, q => ⟨q.v, q.u, q.x, q.y⟩
  | true, true, false, false, q => ⟨q.x, q.y, q.u, q.v⟩
  | true, true, false, true, q => ⟨q.x, q.u, q.v, q.y⟩
  | true, true, true, false, q => ⟨q.y, q.u, q.v, q.x⟩
  | true, true, true, true, q => ⟨q.u, q.v, q.x, q.y⟩

def restoreOrder {α : Type} : Bool → Bool → Bool → Bool → Four α → Four α
  | false, false, false, false, q => ⟨q.u, q.v, q.x, q.y⟩
  | false, false, false, true, q => ⟨q.u, q.v, q.x, q.y⟩
  | false, false, true, false, q => ⟨q.u, q.v, q.y, q.x⟩
  | false, false, true, true, q => ⟨q.u, q.v, q.x, q.y⟩
  | false, true, false, false, q => ⟨q.u, q.y, q.v, q.x⟩
  | false, true, false, true, q => ⟨q.u, q.x, q.v, q.y⟩
  | false, true, true, false, q => ⟨q.u, q.x, q.y, q.v⟩
  | false, true, true, true, q => ⟨q.u, q.v, q.x, q.y⟩
  | true, false, false, false, q => ⟨q.y, q.u, q.v, q.x⟩
  | true, false, false, true, q => ⟨q.x, q.u, q.v, q.y⟩
  | true, false, true, false, q => ⟨q.x, q.u, q.y, q.v⟩
  | true, false, true, true, q => ⟨q.v, q.u, q.x, q.y⟩
  | true, true, false, false, q => ⟨q.x, q.y, q.u, q.v⟩
  | true, true, false, true, q => ⟨q.v, q.x, q.u, q.y⟩
  | true, true, true, false, q => ⟨q.v, q.x, q.y, q.u⟩
  | true, true, true, true, q => ⟨q.u, q.v, q.x, q.y⟩

theorem restore_sort {α : Type} (a b c d : Bool) (q : Four α) :
    restoreOrder a b c d (sortSides a b c d q) = q := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem sort_restore {α : Type} (a b c d : Bool) (q : Four α) :
    sortSides a b c d (restoreOrder a b c d q) = q := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def tag {α : Type} (b : Bool) (u : α) : Sum α α := if b then Sum.inr u else Sum.inl u

def sequence {α : Type} (a b c d : Bool) (q : Four α) : List (Sum α α) :=
  let v := restoreOrder a b c d q
  [tag a v.u, tag b v.v, tag c v.x, tag d v.y]

def negative (n : Nat) (x z : Word n) : Bool := decide (sign n x z = -1)

theorem odd_parity (n : Nat) (x y z w : Word n) :
    odd n x y z w =
      (if parity (parity (negative n x z) (negative n x w))
        (parity (negative n y z) (negative n y w)) then 1 else 0) := by
  rcases unit_sign n x z with a | a <;> rcases unit_sign n x w with b | b <;>
    rcases unit_sign n y z with c | c <;> rcases unit_sign n y w with d | d <;>
    simp [odd, rectangle, negative, parity, a, b, c, d]

def score (n : Nat) : Bool → Bool → Bool → Bool → Four (Word n) → Int
  | false, false, false, false, _ => 0
  | false, false, false, true, _ => 1
  | false, false, true, false, _ => 1
  | false, false, true, true, q => odd n q.u q.v q.x q.y
  | false, true, false, false, _ => 1
  | false, true, false, true, q => odd n q.u q.v q.x q.y
  | false, true, true, false, q => odd n q.u q.v q.x q.y
  | false, true, true, true, _ => 1
  | true, false, false, false, _ => 1
  | true, false, false, true, q => odd n q.u q.v q.x q.y
  | true, false, true, false, q => odd n q.u q.v q.x q.y
  | true, false, true, true, _ => 1
  | true, true, false, false, q => odd n q.u q.v q.x q.y
  | true, true, false, true, _ => 1
  | true, true, true, false, _ => 1
  | true, true, true, true, _ => 0

theorem score_is_edge (n : Nat) (a b c d : Bool) (q : Four (Word n)) :
    score n a b c d q =
      (if parityEdge (negative n) (sequence a b c d q) then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | rfl | exact odd_parity n q.u q.v q.x q.y

def bitTotal (f : Bool → Int) : Int := f false + f true

/-- The number of ordered template edges for equal weights on both sides and all words. -/
def edgeCount (n : Nat) : Int :=
  bitTotal fun a => bitTotal fun b => bitTotal fun c => bitTotal fun d =>
    fourfold n fun u v x y => score n a b c d ⟨u,v,x,y⟩

theorem fourfold_const (n : Nat) (t : Int) :
    fourfold n (fun _ _ _ _ => t) = size n * (size n * (size n * (size n * t))) := by
  simp only [fourfold, total_const]

theorem exact_edge_count (n : Nat) :
    edgeCount n = 11 * (size n * (size n * (size n * size n))) -
      3 * (size n * (size n * size n)) := by
  have h : 2 * fourfold n (fun u v x y => odd n u v x y) =
      size n * (size n * (size n * size n)) - size n * (size n * size n) := twice_odd n
  simp only [edgeCount, bitTotal, score, fourfold_const, Int.mul_zero, Int.mul_one]
  omega

#print axioms restore_sort
#print axioms score_is_edge
#print axioms exact_edge_count
end FleetHelpers.WalshOrthogonality
