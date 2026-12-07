prelude
import ActualSingletonStrips

namespace Rule30AnnulusPulse

open Rule30LeftSeed (physical run)
open Rule30SeedFlux (bit settled rel)
open Rule30DeepCut (row71609 true_row)
open Rule30SilentStrips (word)
open Rule30Flux16 (mask)

/-- Physical offset j pairs the two sites j−t and j+1−t on the left side. -/
def source (j s : Nat) := settled (j+1) s && settled (j+2) s

def position : Fin 3 → Nat := fun i=>if i.val=0 then 53481 else if i.val=1 then 53508 else 53523
def input : Fin 3 → Nat := fun i=>if i.val=0 then 309 else if i.val=1 then 256 else 16576
def output : Fin 3 → Nat := fun i=>if i.val=0 then 0x7878 else if i.val=1 then 0xe1e1 else 0xb4b4

private theorem read_cell (j s : Nat) (hj : j<53562) :
    settled (j+1) s=(run 53562 row71609 (rel s)).testBit j := by
  change bit 1 (71609+rel s) (((j+1:Nat):Int)-1)=_
  rw [show ((j+1:Nat):Int)-1=(j:Int) by omega,
    Rule30SeedFlux.bit_row 53562 1 71609 row71609 (rel s) true_row (j:Int) (by omega)]
  simp [Rule30Packed.read]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem observations : ∀q : Fin 16, ∀i : Fin 3,
    (let r:=run 53562 row71609 q.val
     r.testBit (position i) && r.testBit (position i+1))=word (input i) (71609+q.val) := by
  decide +kernel

private theorem small : ∀ i : Fin 3, position i+1<53562 := by decide +kernel

/-- Three genuine neighbouring-cell products on the settled singleton orbit. -/
theorem exact_source (i : Fin 3) : source (position i)=word (input i) := by
  funext s
  have bound:=small i
  change (settled (position i+1) s && settled ((position i+1)+1) s)=_
  rw [read_cell _ _ (by omega),read_cell _ _ bound]
  have q:=observations ⟨rel s,Nat.mod_lt _ (by decide)⟩ i
  exact q.trans (congrArg (Nat.testBit (input i))
    (show (71609+rel s)%16=s%16 by unfold rel; omega))

private theorem tables : ∀i : Fin 3, ∀t : Fin 16,
    mask (1+position i) (word (input i)) t.val=word (output i) t.val ∧
    word (output i) (t.val+4)= !word (output i) t.val := by decide +kernel

theorem exact_response (i : Fin 3) (t : Nat) :
    mask (1+position i) (source (position i)) t=word (output i) t := by
  rw [exact_source]
  simpa only [Rule30SilentStrips.normalize,word,Nat.mod_mod] using
    (tables i ⟨t%16,Nat.mod_lt _ (by decide)⟩).1

/-- Each of the three individual pair responses flips at every four-phase shift. -/
theorem always_changes (i : Fin 3) (t : Nat) :
    mask (1+position i) (source (position i)) (t+4)=
      !mask (1+position i) (source (position i)) t := by
  rw [exact_response,exact_response]
  simpa only [word,Nat.mod_add_mod,Nat.mod_mod] using
    (tables i ⟨t%16,Nat.mod_lt _ (by decide)⟩).2

private theorem pulse_table : ∀ i : Fin 16, word 256 i.val=decide (i.val%16=8) := by
  decide +kernel

/-- At every actual age 71609+n these two adjacent moving cells are simultaneously
black exactly on absolute phase 8 modulo 16. -/
theorem physical_pulse (n : Nat) :
    (physical 1 (71609+n) ((53508:Int)-((71609+n:Nat):Int)) &&
     physical 1 (71609+n) ((53509:Int)-((71609+n:Nat):Int)))=decide ((71609+n)%16=8) := by
  let t:=71609+n
  have p:=congrFun (exact_source ⟨1,by decide⟩) t
  change (settled 53509 t && settled 53510 t)=word 256 t at p
  rw [Rule30SeedFlux.settled_physical 53509 n (by decide),
      Rule30SeedFlux.settled_physical 53510 n (by decide)] at p
  have f : word 256 t=decide (t%16=8) := by
    simpa only [word,Nat.mod_mod] using pulse_table ⟨t%16,Nat.mod_lt _ (by decide)⟩
  exact p.trans f

end Rule30AnnulusPulse
#print axioms Rule30AnnulusPulse.exact_source
#print axioms Rule30AnnulusPulse.exact_response
#print axioms Rule30AnnulusPulse.always_changes
#print axioms Rule30AnnulusPulse.physical_pulse
