module
public import JoinedNumericCore

@[expose] public section
local notation "ℕ" => Nat
local notation "ℤ" => Int

namespace W844MiddleSlice4_1.SegmentSplit
open H2Seg H2Demo H2MiddleSweep

structure Result where
  rough : ℕ
  mask : ℕ
  total : ℤ
  stopped : Bool
deriving DecidableEq

noncomputable def block (x y A S P N : ℕ) : List ℕ → ℕ → ℕ → Result
  | [], rough, mask => ⟨rough, mask, 0, false⟩
  | p :: rest, rough, mask =>
    let w := x / p
    if Nat.ble (w / (2*A+1)) p then ⟨rough, mask, 0, true⟩ else
    let next := nextR rough y p
    let positive := P &&& next
    let negative := N &&& next
    let phase := (A + (p+1)/2) % p
    let kept := mask &&& (cpat p (depthOf S p) (S+p) >>> phase)
    let contribution := if 17 ≤ p then
      Joined.piece mask positive negative w (y/p+1) (y+1) A S else 0
    let following := block x y A S P N rest next kept
    ⟨following.rough, following.mask, contribution + following.total, following.stopped⟩

theorem append_block (x y A S P N : ℕ) (ps qs : List ℕ) (r m : ℕ) :
    Joined.evaluate y A S (Prepared.rows x y S P N (ps ++ qs) r) m =
      let result := block x y A S P N ps r m
      result.total + if result.stopped then 0 else
        Joined.evaluate y A S (Prepared.rows x y S P N qs result.rough) result.mask := by
  induction ps generalizing r m with
  | nil => simp [block]
  | cons p ps ih =>
    simp only [List.cons_append, Prepared.rows, Joined.evaluate, block]
    split
    · simp_all
    · simp_all [Int.add_assoc]

theorem continue_block (x y A S P N : ℕ) (ps qs : List ℕ) (r m nr nm : ℕ)
    (v : ℤ) (h : block x y A S P N ps r m = ⟨nr, nm, v, false⟩) :
    Joined.evaluate y A S (Prepared.rows x y S P N (ps ++ qs) r) m =
      v + Joined.evaluate y A S (Prepared.rows x y S P N qs nr) nm := by
  rw [append_block, h]
  rfl

end W844MiddleSlice4_1.SegmentSplit
#print axioms W844MiddleSlice4_1.SegmentSplit.append_block
#print axioms W844MiddleSlice4_1.SegmentSplit.continue_block
