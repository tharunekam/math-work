import Std

namespace OMA.Erdos142Dense24
namespace SparseEnumeration

/-- A finite bitset supported at positions greater than or equal to its offset. -/
structure Piece where
  offset : Nat
  bits : Nat

def Piece.merge (a b : Piece) : Piece :=
  if a.offset ≤ b.offset then ⟨a.offset, a.bits ||| (b.bits <<< (b.offset-a.offset))⟩
  else ⟨b.offset, b.bits ||| (a.bits <<< (a.offset-b.offset))⟩

def Supported (ws : List Nat) (a : Piece) : Prop :=
  ∀ j, a.bits.testBit j = true → a.offset+j ∈ ws

theorem merge_supported {ws : List Nat} {a b : Piece} (ha : Supported ws a) (hb : Supported ws b) :
    Supported ws (a.merge b) := by
  intro j h
  have aux (x y : Piece) (hx : Supported ws x) (hy : Supported ws y) (order : x.offset ≤ y.offset)
      (hit : (x.bits ||| (y.bits <<< (y.offset-x.offset))).testBit j = true) : x.offset+j ∈ ws := by
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with first | shifted
    · exact hx _ first
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at shifted
      have point := hy _ shifted.2
      rwa [show y.offset+(j-(y.offset-x.offset)) = x.offset+j by omega] at point
  by_cases order : a.offset ≤ b.offset
  · simp only [Piece.merge,if_pos order] at h ⊢
    exact aux a b ha hb order h
  · simp only [Piece.merge,if_neg order] at h ⊢
    exact aux b a hb ha (by omega) h

def pairs : List Piece → List Piece
  | [] => []
  | [a] => [a]
  | a::b::rest => a.merge b :: pairs rest

theorem pairs_supported {ws : List Nat} : ∀ xs, (∀ x ∈ xs, Supported ws x) →
    ∀ x ∈ pairs xs, Supported ws x
  | [], _, x, h => by simp [pairs] at h
  | [a], hs, x, h => by simpa only [pairs] using hs x h
  | a::b::rest, hs, x, h => by
    simp only [pairs,List.mem_cons] at h
    rcases h with rfl | found
    · exact merge_supported (hs _ (by simp)) (hs _ (by simp))
    · exact pairs_supported rest (fun y hy => hs y (by simp [hy])) x found

def collect : Nat → List Piece → Piece
  | 0, _ => ⟨0,0⟩
  | _+1, [] => ⟨0,0⟩
  | _+1, [x] => x
  | fuel+1, a::b::rest => collect fuel (pairs (a::b::rest))

theorem collect_supported {ws : List Nat} : ∀ fuel xs, (∀ x ∈ xs, Supported ws x) →
    Supported ws (collect fuel xs) := by
  intro fuel
  induction fuel with
  | zero => intro xs _ j h; simp [collect] at h
  | succ fuel ih =>
    intro xs hs
    cases xs with
    | nil => intro j h; simp [collect] at h
    | cons a rest =>
      cases rest with
      | nil => exact hs a (by simp)
      | cons b rest => exact ih _ (pairs_supported _ hs)

def sparseListed (ws : List Nat) : Nat :=
  let p := collect ws.length (ws.map fun w => ⟨w,1⟩)
  p.bits <<< p.offset

theorem mem_of_sparse {w : Nat} (ws : List Nat) (hit : (sparseListed ws).testBit w = true) : w ∈ ws := by
  let xs : List Piece := ws.map fun u => ⟨u,1⟩
  let p := collect ws.length xs
  have safe : Supported ws p := collect_supported _ _ (by
    intro x hx
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp hx
    intro j bit
    change (1 : Nat).testBit j = true at bit
    have atZero : (0 : Nat) = j := by
      rw [show (1 : Nat) = 2^0 by decide,Nat.testBit_two_pow,decide_eq_true_eq] at bit
      omega
    subst j
    simpa using mem)
  change (p.bits <<< p.offset).testBit w = true at hit
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
  have mem := safe _ hit.2
  rwa [show p.offset+(w-p.offset)=w by omega] at mem

end SparseEnumeration
end OMA.Erdos142Dense24
