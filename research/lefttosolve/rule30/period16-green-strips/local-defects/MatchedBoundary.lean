prelude
import NextBoundary

namespace Rule30MatchedBoundary

open Rule30SeedFlux (settled rel col bit bit_row)
open Rule30LeftSeed (run from_return)
open Rule30DeepCut (row71609 true_row loop)
open Rule30Packed (read)
open Rule30Flux16 (mask)
open Rule30PairFlux (total pair)
open Rule30SilentStrips (word)

private theorem sample_eq (j n : Nat) (hj : j≤53562) :
    col j n = read (run 53562 row71609 n) ((j:Int)-1) :=
  bit_row 53562 1 71609 row71609 n true_row _ (by omega)

private theorem tick (j n : Nat) :
    col (j+2) (n+1)=(col j n ^^ (col (j+1) n || col (j+2) n)) := by
  unfold col
  rw [show 71609+(n+1)=71609+n+1 by omega,Rule30SeedFlux.bit_tick,
    show ((j+2:Nat):Int)-1-2=(j:Int)-1 by omega,
    show ((j+2:Nat):Int)-1-1=((j+1:Nat):Int)-1 by omega]

private theorem cyclic_tick (j s : Nat) (hj : j+2≤53562) :
    settled (j+2) ((s+1)%16)=(settled j s ^^ (settled (j+1) s || settled (j+2) s)) := by
  unfold settled
  have phase : rel ((s+1)%16)=(rel s+1)%16 := by unfold rel; omega
  have cyc : col (j+2) ((rel s+1)%16)=col (j+2) (rel s+1) := by
    rw [sample_eq _ _ hj,sample_eq _ _ hj,from_return _ _ _ loop]
  rw [phase,cyc,tick]

private theorem captured (j w : Nat) (hj : j<53562)
    (table : ∀ i : Fin 16, (run 53562 row71609 i.val).testBit j = word w (71609+i.val)) :
    settled (j+1)=word w := by
  funext s
  change col (j+1) (rel s)=word w s
  rw [sample_eq _ _ (by omega),show ((j+1:Nat):Int)-1=(j:Int) by omega]
  have readn (r : Nat) : read r (j:Int)=r.testBit j := by simp [Rule30Packed.read]
  rw [readn]
  have z:=table ⟨rel s,Nat.mod_lt _ (by decide)⟩
  have phase : (71609+rel s)%16=s%16 := by unfold rel; omega
  exact z.trans (congrArg (Nat.testBit w) phase)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem sample_table : ∀ i : Fin 16,
    (run 53562 row71609 i.val).testBit 0=word 65535 (71609+i.val) ∧
    (run 53562 row71609 i.val).testBit 53540=word 7167 (71609+i.val) ∧
    (run 53562 row71609 i.val).testBit 53541=word 60577 (71609+i.val) := by decide +kernel

private theorem outer : settled 0=word 0 := by
  funext s
  change col 0 (rel s)=word 0 s
  rw [sample_eq _ _ (by decide)]
  simp [Rule30Packed.read,word]

private theorem boundary_table : ∀ t : Fin 16,
    ((mask 1 (word 0) t.val ^^ (mask 1 (word 65535) t.val ^^ mask 2 (word 65535) t.val)) ^^
     (mask 53542 (word 7167) t.val ^^ (mask 53542 (word 60577) t.val ^^
      mask 53543 (word 60577) t.val)))=word 0xeeee t.val := by decide +kernel

def left (t : Nat) := total (fun j => mask (1+j)
  (pair (settled (j+1)) (settled (j+2))) t) 53541

/-- The 53,541-pair singleton strip has nonzero phase word 0xeeee. -/
theorem left_value (t : Nat) : left t = word 0xeeee t := by
  have one:=captured 0 65535 (by decide) (fun i=>(sample_table i).1)
  have a:=captured 53540 7167 (by decide) (fun i=>(sample_table i).2.1)
  have b:=captured 53541 60577 (by decide) (fun i=>(sample_table i).2.2)
  unfold left
  rw [Rule30PairFlux.bounded_left mask Rule30Flux16.linear Rule30Flux16.diff_mask settled 53541 t
    (by intro j s; unfold settled rel; rw [Nat.mod_add_mod])
    (by intro j hj s; exact cyclic_tick j s (by omega))]
  change ((mask 1 (settled 0) t ^^ (mask 1 (settled 1) t ^^ mask 2 (settled 1) t)) ^^
    (mask 53542 (settled 53541) t ^^ (mask 53542 (settled 53542) t ^^
      mask 53543 (settled 53542) t)))=_
  rw [outer,one,a,b]
  simpa only [Rule30SilentStrips.normalize,word,Nat.mod_mod] using
    (boundary_table ⟨t%16,Nat.mod_lt _ (by decide)⟩)

/-- The two enlarged strips agree at every phase, and cancel exactly together. -/
theorem matched (t : Nat) : left t=Rule30NextBoundary.right t ∧
    (left t ^^ Rule30NextBoundary.right t)=false := by
  rw [left_value,(Rule30NextBoundary.enlarged t).2]
  simp

end Rule30MatchedBoundary
#print axioms Rule30MatchedBoundary.left_value
#print axioms Rule30MatchedBoundary.matched
