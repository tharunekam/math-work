import W51CenterEightNumbers
import W51CoverageArithmetic
import W51CoveragePhysical
import W51CausalLift
import W51MemoryForcing

/-! Sharp center-only deadline for the full eight-reading physical language. -/

namespace W51.CenterEight.Result
open W51.CenterEight.Data W51.CenterEight.Numbers W51.CenterCoverage W51.CenterCoverage.Physical
open W51.Gap16Packed.Spacetime W51.SevenHistory

def OccursBy (s : Nat → Int → Bool) (T w : Nat) (z : Bool) : Prop :=
  ∃ A, A+8≤T ∧ (∀ j, j<8 → s (A+j) 0=w.testBit j) ∧ s (A+8) 1=z

def Covers (s : Nat → Int → Bool) (T : Nat) : Prop :=
  ∀ w, w<256 → ∀ z, allowed w z=true → OccursBy s T w z

private theorem state_at (A i : Nat) (hi : i≤125) (earlier : Chain.age i≤A+7) :
    fromAnchor A i=atTime (A+7) := by
  have joined := run_add (Chain.age i) (A+7-Chain.age i) 0 initial
  rw [show Chain.age i+(A+7-Chain.age i)=A+7 by omega,Nat.zero_add,Arithmetic.checked i hi] at joined
  exact joined.symm

private theorem clipped : ∀ (w : Fin 256) (j : Fin 7), (w.val%128).testBit j.val=w.val.testBit j.val := by
  decide +kernel

theorem occurs (s : Nat → Int → Bool) (start : ∀ c, s 0 c=decide (c=0)) (update : Evolves s)
    (w : Nat) (hw : w<256) (z : Bool) (ok : allowed w z=true) : OccursBy s 101072 w z := by
  let A := startAge w z
  let i := which w z
  have record := witness w hw z ok
  have center (t : Nat) : (rows t).testBit t=s t 0 := by simpa using physical s start update t t
  have east (t : Nat) : (rows t).testBit (t+1)=s t 1 := by simpa using physical s start update t (t+1)
  refine ⟨A,record.1,?_⟩
  by_cases early : A+8≤3934
  · obtain ⟨before,after⟩ := early_bits w z record early
    constructor
    · intro j hj
      have bit := before ⟨j,hj⟩
      change (W51.ThreeRows.sample (A+j)).testBit (A+j)=w.testBit j at bit
      rw [W51.ThreeRows.correct (A+j) (by omega),center] at bit
      exact bit
    · change (W51.ThreeRows.sample (A+8)).testBit (A+9)=z at after
      rw [W51.ThreeRows.correct (A+8) early] at after
      exact (east (A+8)).symm.trans after
  · obtain ⟨hi,start_,oldest,newest,last⟩ := late_bits w z record early
    change i≤125 at hi
    change Chain.age i≤A+7 at start_
    change (fromAnchor A i).history=w%128 at oldest
    change (fromAnchor A i).row.testBit (A+7)=w.testBit 7 at newest
    change (rowStep (fromAnchor A i).row).testBit (A+9)=z at last
    have disk := state_at A i hi start_
    rw [disk] at oldest
    rw [disk,row_eq,center] at newest
    rw [disk,row_eq] at last
    change (rows (A+8)).testBit (A+9)=z at last
    refine ⟨?_,(east (A+8)).symm.trans last⟩
    intro j hj
    by_cases prefix_ : j<7
    · have bit := recent_seven A j prefix_
      rw [oldest,clipped ⟨w,hw⟩ ⟨j,prefix_⟩,center] at bit
      exact bit.symm
    · obtain rfl : j=7 := by omega
      exact newest

private theorem parent_first (s : Nat → Int → Bool) (start : ∀ c, s 0 c=decide (c=0)) (update : Evolves s)
    (A : Nat) (word : W51.CausalLift.Prefix s 0 7 (fun _ => false) A) (cell : s (A+7) 1=false) :
    101070≤A+7 := by
  by_cases bound : 101070≤A+7
  · exact bound
  · exfalso
    have past := (observation s start update 101070 0 (by decide) false).mpr
      ⟨A,by omega,fun j hj => (word j hj).trans (by simp),cell⟩
    have value := Arithmetic.checked 124 (by decide)
    change atTime 101070=Chain.checkpoint 124 at value
    rw [value] at past
    have missing : (Chain.checkpoint 124).seen.testBit (tag 0 false)=false := by decide +kernel
    rw [missing] at past
    contradiction

/-- Both diagonal continuations of the last seven-white parent are admissible.
They cannot be first seen at the same age, even if observed without any gaps. -/
theorem least_complete (s : Nat → Int → Bool) (start : ∀ c, s 0 c=decide (c=0)) (update : Evolves s)
    (T : Nat) : Covers s T ↔ 101072≤T := by
  constructor
  · intro all
    apply W51.CausalLift.two_tick_delay s update 0 7 (fun _ => false) 101070 T (parent_first s start update)
    · obtain ⟨A,lim,word,last⟩ := all 0 (by decide) false (by decide)
      exact ⟨A,lim,fun j hj => (word j (by omega)).trans (by simp),word 7 (by decide),last⟩
    · obtain ⟨A,lim,word,last⟩ := all 128 (by decide) true (by decide)
      have little : ∀ j : Fin 7, (128 : Nat).testBit j.val=false := by decide +kernel
      exact ⟨A,lim,fun j hj => (word j (by omega)).trans (little ⟨j,hj⟩),word 7 (by decide),last⟩
  · intro late w hw z ok
    obtain ⟨A,lim,wall,east⟩ := occurs s start update w hw z ok
    exact ⟨A,by omega,wall,east⟩

private theorem mask : ∀ (w : Fin 256) (z : Bool), allowed w.val z=true ↔
    (W51.MemoryForcing.forced 8 w.val=true → z=W51.MemoryForcing.color 8 w.val) := by decide +kernel

/-- Exactly the same eight-reading language is seen at the singleton center
by this deadline as can be seen at any column of any Rule 30 trajectory. -/
theorem center_language (s : Nat → Int → Bool) (start : ∀ c, s 0 c=decide (c=0)) (update : Evolves s)
    (w : Nat) (hw : w<256) (z : Bool) :
    (∃ (u : Nat → Int → Bool) (A : Nat) (c : Int), Evolves u ∧
      (∀ j, j<8 → u (A+j) c=w.testBit j) ∧ u (A+8) (c+1)=z) ↔ OccursBy s 101072 w z := by
  constructor
  · rintro ⟨u,A,c,step,wall,bit⟩
    apply occurs s start update w hw z
    apply (mask ⟨w,hw⟩ z).mpr
    exact fun yes => bit.symm.trans (W51.MemoryForcing.physical u step A c 8 w (by decide) hw yes wall)
  · rintro ⟨A,_,wall,bit⟩
    exact ⟨s,A,0,update,wall,bit⟩

#print axioms OccursBy
#print axioms Covers
#print axioms occurs
#print axioms least_complete
#print axioms center_language
end W51.CenterEight.Result
