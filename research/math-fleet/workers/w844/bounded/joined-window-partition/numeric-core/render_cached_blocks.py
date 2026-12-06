"""Transport the original evaluator to the eight authenticated popcount mask literals."""
from pathlib import Path
import hashlib,json
p=Path(__file__).resolve().parent
donor=(p/'JoinedNumericCore.lean').read_text()
def between(source,start,end):
 assert source.count(start)==1
 return source[source.index(start):source.index(end,source.index(start))]
piece=between(donor,'noncomputable def piece (mask positive negative','end W844MiddleSlice4_1.Joined').replace('chunkExact 524286','CachedLevels.chunk 524286').replace('cutCountE ','CachedLevels.cutCount ')
orig=(p/'JoinedSegmentSplit.lean').read_text();block=between(orig,'noncomputable def block (x y A S P N','theorem append_block').replace('Joined.piece mask','piece mask')
pre="""module
public import CachedLevels

@[expose] public section
local notation "ℕ" => Nat
local notation "ℤ" => Int

namespace W844MiddleSlice4_1.CachedBlocks
open H2MiddleRange H2EasyI W844MiddleExact Prepared
open H2Seg H2Demo H2MiddleSweep SegmentSplit

"""
s=pre+piece+"""
theorem piece_eq (mask positive negative w a b A S : Nat) :
    piece mask positive negative w a b A S = Joined.piece mask positive negative w a b A S := by
  simp only [piece, Joined.piece, CachedLevels.chunk_eq, CachedLevels.cutCount_eq]

"""+block+"""
theorem block_eq (x y A S P N : Nat) (ps : List Nat) (r m : Nat) :
    block x y A S P N ps r m = SegmentSplit.block x y A S P N ps r m := by
  induction ps generalizing r m with
  | nil => rfl
  | cons p ps ih =>
      simp only [block, SegmentSplit.block, piece_eq, ih]

end W844MiddleSlice4_1.CachedBlocks
#print axioms W844MiddleSlice4_1.CachedBlocks.piece_eq
#print axioms W844MiddleSlice4_1.CachedBlocks.block_eq
"""
(p/'CachedBlocks.lean').write_text(s)
pilot=(p/'Sub0_2unit0.lean').read_text().replace('public import Sub0_2Values','public import Sub0_2Values\npublic import CachedBlocks').replace('noncomputable def unit0 :','noncomputable def cached_unit0 :').replace('⟨by decide +kernel⟩','⟨by\n  rw [← W844MiddleSlice4_1.CachedBlocks.block_eq]\n  decide +kernel⟩').replace('Sub0_2.unit0\n','Sub0_2.cached_unit0\n')
(p/'CachedPilot.lean').write_text(pilot)
print(len(s.encode()),len(pilot.encode()))
