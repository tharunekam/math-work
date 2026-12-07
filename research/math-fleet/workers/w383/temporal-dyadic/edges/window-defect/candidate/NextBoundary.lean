prelude
import ActualSingletonStrips

namespace Rule30NextBoundary

open Rule30SeedFlux (settled rel col bit bit_row)
open Rule30LeftSeed (run physical)
open Rule30DeepCut (row71609 true_row)
open Rule30PairFlux (total pair)
open Rule30SilentStrips (word)
open Rule30Flux16 (mask)
open Rule30NewtonPhysical (diag)

private theorem left_inner (s : Nat) : settled 53452 s = word 27638 s := by
  change bit 1 (71609+rel s) 53451 = (27638:Nat).testBit (s%16)
  rw [←Rule30SeedFlux.physical_bit,Rule30DeepCut.true_53451]
  congr 1
  unfold rel
  omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem next_samples : ∀ i : Fin 16,
    (run 53562 row71609 i.val).testBit 53452 = (17855:Nat).testBit ((71609+i.val)%16) := by
  decide +kernel

/-- The very next left cell after the two boundary words has this exact temporal trace. -/
theorem left_next_word (s : Nat) : settled 53453 s = word 17855 s := by
  change bit 1 (71609+rel s) 53452 = (17855:Nat).testBit (s%16)
  rw [bit_row 53562 1 71609 row71609 (rel s) true_row 53452 (by decide)]
  change (run 53562 row71609 (rel s)).testBit 53452 = _
  have p:=next_samples ⟨rel s,Nat.mod_lt _ (by decide)⟩
  have align : (71609+rel s)%16=s%16 := by unfold rel; omega
  exact p.trans (congrArg ((17855:Nat).testBit) align)

private theorem singleton : Rule30DyadicAnd.Seed (physical 1) := by
  intro i
  change Rule30Packed.read 1 (i+(0:Int))=decide (i=0)
  simpa only [Int.add_zero] using Rule30Packed.read_singleton i

private theorem local_table : ∀ t : Fin 16,
    mask 53452 (pair (word 27638) (word 17855)) t.val = word 0xd2d2 t.val ∧
    mask 5 (pair (word 52428) (word 46260)) t.val = word 0xeeee t.val ∧
    (word 0xd2d2 t.val ^^ word 0xeeee t.val) =
      decide (2≤t.val%8 ∧ t.val%8≤5) := by decide +kernel

def left (t : Nat) := total (fun j => mask (1+j)
  (pair (settled (j+1)) (settled (j+2))) t) 53452

def right (t : Nat) := total (fun j => mask (2+j)
  (pair (diag (physical 1) j) (diag (physical 1) (j+1))) t) 4

/-- After adding one adjacent pair at each interface, both remainders are explicit. -/
theorem enlarged (t : Nat) :
    left t = word 0xd2d2 t ∧ right t = word 0xeeee t := by
  have base:=Rule30SeedFlux.actual_both t
  have tbl:=local_table ⟨t%16,Nat.mod_lt _ (by decide)⟩
  have L : mask 53452 (pair (word 27638) (word 17855)) t=word 0xd2d2 t := by
    simpa only [Rule30SilentStrips.normalize,word,Nat.mod_mod] using tbl.1
  have R : mask 5 (pair (word 52428) (word 46260)) t=word 0xeeee t := by
    simpa only [Rule30SilentStrips.normalize,word,Nat.mod_mod] using tbl.2.1
  have r3 : diag (physical 1) 3 = word 52428 :=
    funext fun s=>Rule30TrueRight.trace _ singleton (Rule30LeftSeed.physical_rule 1) s 3 (by decide)
  have r4 : diag (physical 1) 4 = word 46260 :=
    funext fun s=>Rule30TrueRight.trace _ singleton (Rule30LeftSeed.physical_rule 1) s 4 (by decide)
  constructor
  · change (total _ 53451 ^^ mask 53452 (pair (settled 53452) (settled 53453)) t)=_
    rw [base.1,Bool.false_xor,funext left_inner,funext left_next_word,L]
  · change (total _ 3 ^^ mask 5 (pair (diag (physical 1) 3) (diag (physical 1) 4)) t)=_
    rw [base.2,Bool.false_xor,r3,r4,R]

/-- The combined enlarged contribution is nonzero in exactly half of output phases. -/
theorem joint (t : Nat) :
    (left t ^^ right t)=decide (2≤t%8 ∧ t%8≤5) := by
  rw [(enlarged t).1,(enlarged t).2]
  have h:=(local_table ⟨t%16,Nat.mod_lt _ (by decide)⟩).2.2
  simpa only [word,Nat.mod_mod,show (t%16)%8=t%8 by omega] using h

end Rule30NextBoundary
#print axioms Rule30NextBoundary.left_next_word
#print axioms Rule30NextBoundary.enlarged
#print axioms Rule30NextBoundary.joint
