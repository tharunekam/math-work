module
public import CachedLevels

@[expose] public section
local notation "ℕ" => Nat
local notation "ℤ" => Int

namespace W844MiddleSlice4_1.CachedBlocks
open H2MiddleRange H2EasyI W844MiddleExact Prepared
open H2Seg H2Demo H2MiddleSweep SegmentSplit

noncomputable def piece (mask positive negative w a b A S : ℕ) : ℤ :=
  let u := cut w a b (A+S)
  let v := cut w a b A
  let project := fun n => target w n - A
  W844.JoinedSlices.joined CachedLevels.chunk 524286 mask S
    ((CachedLevels.cutCount positive a u : ℤ) - CachedLevels.cutCount negative a u)
    ((ivalA positive u v).reverse.map project) ((ivalA negative u v).reverse.map project)

theorem piece_eq (mask positive negative w a b A S : Nat) :
    piece mask positive negative w a b A S = Joined.piece mask positive negative w a b A S := by
  simp only [piece, Joined.piece, CachedLevels.chunk_eq, CachedLevels.cutCount_eq]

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
      piece mask positive negative w (y/p+1) (y+1) A S else 0
    let following := block x y A S P N rest next kept
    ⟨following.rough, following.mask, contribution + following.total, following.stopped⟩


theorem block_eq (x y A S P N : Nat) (ps : List Nat) (r m : Nat) :
    block x y A S P N ps r m = SegmentSplit.block x y A S P N ps r m := by
  induction ps generalizing r m with
  | nil => rfl
  | cons p ps ih =>
      simp only [block, SegmentSplit.block, piece_eq, ih]

end W844MiddleSlice4_1.CachedBlocks
#print axioms W844MiddleSlice4_1.CachedBlocks.piece_eq
#print axioms W844MiddleSlice4_1.CachedBlocks.block_eq
