"""Transport the popcount fold through the kernel's exact bit-shift distributivity."""
from pathlib import Path
p=Path(__file__).resolve().parent
s="""module
public import ShiftedMaskedPart
public import CachedBlocks

@[expose] public section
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
"""
orig=(p/'CachedBlocks.lean').read_text().split('namespace W844MiddleSlice4_1.CachedBlocks\n',1)[1].split('end W844MiddleSlice4_1.CachedBlocks')[0]
q=orig.replace('CachedLevels.chunk','ShiftCounts.chunk').replace('CachedLevels.cutCount','ShiftCounts.cutCount').replace('Joined.piece mask positive negative w a b A S := by','CachedBlocks.piece mask positive negative w a b A S := by').replace('piece, Joined.piece','piece, CachedBlocks.piece').replace('= SegmentSplit.block x y A S P N ps r m := by','= CachedBlocks.block x y A S P N ps r m := by').replace('block, SegmentSplit.block','block, CachedBlocks.block')
s=s.replace('@[expose] public section','@[expose] public section\nlocal notation "ℕ" => Nat\nlocal notation "ℤ" => Int')+'\nnamespace W844MiddleSlice4_1.ShiftBlocks\n'+q+'end W844MiddleSlice4_1.ShiftBlocks\n#print axioms W844MiddleSlice4_1.ShiftBlocks.block_eq\n'
(p/'ShiftBlocks.lean').write_text(s)
t=(p/'CachedPilot.lean').read_text().replace('public import CachedBlocks','public import ShiftBlocks').replace('cached_unit0','shifted_unit0').replace('rw [← W844MiddleSlice4_1.CachedBlocks.block_eq]','rw [← W844MiddleSlice4_1.CachedBlocks.block_eq, ← W844MiddleSlice4_1.ShiftBlocks.block_eq]')
(p/'ShiftPilot.lean').write_text(t)
