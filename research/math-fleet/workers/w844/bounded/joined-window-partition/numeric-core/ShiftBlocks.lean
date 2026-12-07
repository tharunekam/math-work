module
public import ShiftedMaskedPart
public import CachedBlocks

@[expose] public section
local notation "ℕ" => Nat
local notation "ℤ" => Int
namespace W844MiddleSlice4_1.ShiftCounts
open CachedLevels

noncomputable def fold (u l : Nat) : List Entry → Nat → Nat
  | [], remainder => remainder
  | e :: rest, remainder => Bool.rec (fold u l rest remainder)
      (shiftSum u e.2.2.1 e.2.1 % e.2.2.2) (Nat.ble l e.1)

theorem fold_eq (u l : Nat) (entries : List Entry) (rest : Nat) :
    fold u l entries rest = CachedLevels.fold u l entries rest := by
  induction entries with
  | nil => rfl
  | cons e es ih => simp only [fold, CachedLevels.fold, ih, shiftSum_eq]

noncomputable def count (u l : Nat) : Nat :=
  fold u l fixed (H1P2E.ecntL u l (H1P2E.levels.drop 8))

theorem count_eq (u l : Nat) : count u l = CachedLevels.count u l :=
  fold_eq u l _ _

noncomputable def chunk (u l : Nat) : Nat :=
  Bool.rec (count (Nat.mod u (Nat.pow 2 l)) l) 0 (Nat.beq l 0)

theorem chunk_eq : chunk = CachedLevels.chunk := by
  funext u l
  simp only [chunk, CachedLevels.chunk, count_eq]

noncomputable def cutCount (u a b : Nat) : Nat :=
  count (Nat.mod (Nat.shiftRight u a) (Nat.pow 2 (Nat.sub b a))) (Nat.sub b a)

theorem cutCount_eq : cutCount = CachedLevels.cutCount := by
  funext u a b
  simp only [cutCount, CachedLevels.cutCount, count_eq]

end W844MiddleSlice4_1.ShiftCounts

namespace W844MiddleSlice4_1.ShiftBlocks
open H2MiddleRange H2EasyI W844MiddleExact Prepared
open H2Seg H2Demo H2MiddleSweep SegmentSplit

noncomputable def piece (mask positive negative w a b A S : ℕ) : ℤ :=
  let u := cut w a b (A+S)
  let v := cut w a b A
  let project := fun n => target w n - A
  W844.JoinedSlices.joined ShiftCounts.chunk 524286 mask S
    ((ShiftCounts.cutCount positive a u : ℤ) - ShiftCounts.cutCount negative a u)
    ((ivalA positive u v).reverse.map project) ((ivalA negative u v).reverse.map project)

theorem piece_eq (mask positive negative w a b A S : Nat) :
    piece mask positive negative w a b A S = CachedBlocks.piece mask positive negative w a b A S := by
  simp only [piece, CachedBlocks.piece, ShiftCounts.chunk_eq, ShiftCounts.cutCount_eq]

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
    block x y A S P N ps r m = CachedBlocks.block x y A S P N ps r m := by
  induction ps generalizing r m with
  | nil => rfl
  | cons p ps ih =>
      simp only [block, CachedBlocks.block, piece_eq, ih]

end W844MiddleSlice4_1.ShiftBlocks
#print axioms W844MiddleSlice4_1.ShiftBlocks.block_eq
