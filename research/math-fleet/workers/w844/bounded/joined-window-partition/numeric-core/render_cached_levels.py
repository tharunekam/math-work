"""Specialize the first eight authenticated original popcount masks to exact numerals."""
from pathlib import Path
import hashlib,json
p=Path(__file__).resolve().parent
levels=[(14,4,2,15),(62,6,4,63),(254,8,5,255),(1022,10,7,1023),(4094,12,9,4095),(16382,14,11,16383),(16384,16,10,65535),(32768,16,11,65535)]
def literal(b,g,w,q):
 mask=((1 << (g*(1<<w)))-1)//((1<<g)-1)
 return f'({b},{g},0x{mask:x},{q})'
constants=',\n  '.join(literal(*v) for v in levels)
s="""module
public import JoinedSegmentSplit

@[expose] public section

namespace W844MiddleSlice4_1.CachedLevels
open H2Seg H2Pop H1P2E

def sumClasses (value strideMask : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => Nat.add (sumClasses value strideMask r) (Nat.shiftRight (Nat.land value (Nat.shiftLeft strideMask r)) r)

theorem sumClasses_eq (value g w r : Nat) :
    sumClasses value (periodic g w) r = classSum value g w r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [sumClasses, classSum, classPart, ih]

abbrev Entry := Nat × Nat × Nat × Nat

def prepare (e : Entry) : Entry :=
  (e.1,e.2.1,periodic e.2.1 e.2.2.1,e.2.2.2)

def fixed : List Entry := [
  """+constants+"""]

set_option maxRecDepth 10000 in
private noncomputable def masksCertificate : PLift ((levels.take 8).map prepare = fixed) :=
  ⟨by decide +kernel⟩

noncomputable def fold (u l : Nat) : List Entry → Nat → Nat
  | [], remainder => remainder
  | e :: rest, remainder => Bool.rec (fold u l rest remainder)
      (sumClasses u e.2.2.1 e.2.1 % e.2.2.2) (Nat.ble l e.1)

theorem fold_eq (u l : Nat) (left right : List Entry) :
    fold u l (left.map prepare) (ecntL u l right) = ecntL u l (left ++ right) := by
  induction left with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.cons_append, fold, prepare, sumClasses_eq, ih]
    rfl

noncomputable def count (u l : Nat) : Nat :=
  fold u l fixed (ecntL u l (levels.drop 8))

theorem count_eq_ecnt (u l : Nat) : count u l = ecnt u l := by
  unfold count ecnt
  rw [← masksCertificate.down, fold_eq, List.take_append_drop]

noncomputable def chunk (u l : Nat) : Nat :=
  Bool.rec (count (Nat.mod u (Nat.pow 2 l)) l) 0 (Nat.beq l 0)

theorem chunk_eq : chunk = W844MiddleExact.chunkExact := by
  funext u l
  simp only [chunk, W844MiddleExact.chunkExact, count_eq_ecnt]

noncomputable def cutCount (u a b : Nat) : Nat :=
  count (Nat.mod (Nat.shiftRight u a) (Nat.pow 2 (Nat.sub b a))) (Nat.sub b a)

theorem cutCount_eq : cutCount = W844MiddleExact.cutCountE := by
  funext u a b
  simp only [cutCount, W844MiddleExact.cutCountE, count_eq_ecnt]

end W844MiddleSlice4_1.CachedLevels

#print axioms W844MiddleSlice4_1.CachedLevels.count_eq_ecnt
#print axioms W844MiddleSlice4_1.CachedLevels.chunk_eq
#print axioms W844MiddleSlice4_1.CachedLevels.cutCount_eq
"""
(p/'CachedLevels.lean').write_text(s)
(p/'cached-level-identities.json').write_text(json.dumps({'original_levels':levels,'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'characters':len(s),'mask_bitlengths':[g*((1<<w)-1)+1 for _,g,w,_ in levels]},indent=2)+'\n')
print(len(s),len(s.encode()))
