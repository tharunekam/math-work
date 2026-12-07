prelude
import AnnulusPulse

namespace Rule30AnnulusCensus

open Rule30AnnulusPulse (source)
open Rule30SeedFlux (settled rel bit)
open Rule30LeftSeed (run)
open Rule30DeepCut (row71609 true_row)
open Rule30SilentStrips (word)
open Rule30Flux16 (mask)

def input (i : Nat) := (0x8a109af000012001078d04090c094808186a0048c340104214508400a08021b407040c00386860cb0280068014b614207400408440b5cda5090009081873924010001002122272824682440ac00289e20b001800d008128810880488200a602804680d0219009008b00a05ea0508610008038810011013503614201120c02d8c2901210160500e520016c0040800089188b33880228c02a8c088940184210481118311087008007004c0400748044824492 >>> (16*i))%65536
def output (i : Nat) := (0xe9380004e2fba3ddeff7e541f75e2ad431b4d6dd147f396d43150c80c2eabcf7e14029c5ce420721a8a1cdb57d5e22c1e400280da2c2129a201899785971b70a9747fdbcd55c7f9d9cc68ae0681b658134342ba38a01d117c6 >>> (8*i))%256

private theorem read_cell (j s : Nat) (hj : j<53562) :
    settled (j+1) s=(run 53562 row71609 (rel s)).testBit j := by
  change bit 1 (71609+rel s) (((j+1:Nat):Int)-1)=_
  rw [show ((j+1:Nat):Int)-1=(j:Int) by omega,
    Rule30SeedFlux.bit_row 53562 1 71609 row71609 (rel s) true_row (j:Int) (by omega)]
  simp [Rule30Packed.read]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem observations : ∀q : Fin 16,
    let r:=run 53562 row71609 q.val
    ∀i : Fin 89, (r.testBit (53452+i.val) && r.testBit (53452+i.val+1))=
      word (input i.val) (71609+q.val) := by decide +kernel

theorem exact_source (i : Nat) (hi : i<89) : source (53452+i)=word (input i) := by
  funext s
  change (settled ((53452+i)+1) s && settled (((53452+i)+1)+1) s)=_
  rw [read_cell _ _ (by omega),read_cell _ _ (by omega)]
  have z:=observations ⟨rel s,Nat.mod_lt _ (by decide)⟩ ⟨i,hi⟩
  exact z.trans (congrArg (Nat.testBit (input i))
    (show (71609+rel s)%16=s%16 by unfold rel; omega))

set_option maxHeartbeats 0 in
private theorem outputs : ∀i : Fin 89, ∀t : Fin 16,
    mask (1+(53452+i.val)) (word (input i.val)) t.val=(output i.val).testBit (t.val%8) := by
  decide +kernel

def response (i t : Nat) := mask (1+(53452+i)) (source (53452+i)) t

theorem exact_response (i t : Nat) (hi : i<89) :
    response i t=(output i).testBit (t%8) := by
  unfold response
  rw [exact_source i hi]
  simpa only [Rule30SilentStrips.normalize,show (t%16)%8=t%8 by omega] using
    (outputs ⟨i,hi⟩ ⟨t%16,Nat.mod_lt _ (by decide)⟩)

def tally (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => tally f n+(f n).toNat

private theorem tally_eq (f g : Nat → Bool) (n : Nat) (h : ∀i,i<n → f i=g i) :
    tally f n=tally g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tally,tally,ih (fun i hi=>h i (by omega)),h n (by omega)]

def tallyFor (t : Nat) := match t%4 with
  | 0 => 39
  | 1 => 47
  | 2 => 35
  | _ => 49

private theorem counts : ∀t : Fin 8,
    tally (fun i=>(output i).testBit (t.val%8) ^^ (output i).testBit ((t.val+4)%8)) 89=
      tallyFor t.val ∧
    Rule30PairFlux.total (fun i=>(output i).testBit (t.val%8)) 89=(0x3c:Nat).testBit (t.val%8) := by
  decide +kernel

/-- Exact number of true adjacent pair masks in the 89-pair interval changing after four phases. -/
theorem four_phase_count (t : Nat) :
    tally (fun i=>response i t ^^ response i (t+4)) 89=tallyFor t := by
  apply Eq.trans (tally_eq _ (fun i=>(output i).testBit (t%8) ^^ (output i).testBit ((t+4)%8)) 89
    (by intro i hi; rw [exact_response i t hi,exact_response i (t+4) hi]))
  simpa only [tallyFor,Nat.mod_mod,Nat.mod_add_mod,show (t%8)%4=t%4 by omega] using
    (counts ⟨t%8,Nat.mod_lt _ (by decide)⟩).1

/-- The actual 89-pair annulus is active in four of every eight phases. -/
theorem aggregate (t : Nat) :
    Rule30PairFlux.total (fun i=>response i t) 89=(0x3c:Nat).testBit (t%8) := by
  rw [Rule30PairFlux.total_congr_before _ (fun i=>(output i).testBit (t%8)) 89
    (fun i hi=>exact_response i t hi)]
  simpa only [Nat.mod_mod] using (counts ⟨t%8,Nat.mod_lt _ (by decide)⟩).2

end Rule30AnnulusCensus
#print axioms Rule30AnnulusCensus.exact_source
#print axioms Rule30AnnulusCensus.exact_response
#print axioms Rule30AnnulusCensus.four_phase_count
#print axioms Rule30AnnulusCensus.aggregate
