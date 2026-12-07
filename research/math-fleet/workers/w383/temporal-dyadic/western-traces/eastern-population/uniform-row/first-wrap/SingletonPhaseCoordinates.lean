prelude
import DyadicCoordinates
import PhaseBijection
import SignedStages

namespace Rule30SingletonPhase
open Rule30FirstWrap (front stageGate signedStage)
open Rule30PairSeparation (RuleLaw)
open Rule30DyadicCoordinates (record before_record record_flip)
open Rule30RecordSampling (Complements readings)

def recordBit (x : Nat → Int → Bool) (delay : Nat → Nat → Nat) (r t : Nat) : Bool :=
  front x (record x (2^r):Int) (t+delay r t)

/-- Each observation time may depend on the phase modulo the preceding period. -/
theorem recordBit_complements (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (delay : Nat → Nat → Nat)
    (predict : ∀ r t, delay r (t+2^r)=delay r t) : Complements (recordBit x delay) := by
  intro r t
  unfold recordBit
  rw [predict,show t+2^r+delay r t=(t+delay r t)+2^r by omega]
  exact record_flip x ux seed _ (Nat.two_pow_pos r) _

/-- Over one period, every joint record pattern occurs at exactly one phase of the actual singleton orbit. -/
theorem every_record_pattern_once (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (delay : Nat → Nat → Nat)
    (predict : ∀r t,delay r (t+2^r)=delay r t) (r : Nat) (v : Rule30FrontSampling.Word r) :
    ∃ t, t<2^r ∧ readings (recordBit x delay) r t=v ∧
      ∀u,u<2^r → readings (recordBit x delay) r u=v → u=t :=
  Rule30RecordSampling.unique_phase _ (recordBit_complements x ux seed delay predict) r v

private theorem bool_ext (a b:Bool) (h:(a=true ↔ b=true)) : a=b := by
  cases a <;> cases b <;> simp_all

/-- The entire earlier odd-column gate is determined before an even record's new bit. -/
theorem even_gate_repeats (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (r k : Nat) (even : record x (2^r)=2*k) (t : Nat) :
    stageGate x (t+2^r) k=stageGate x t k := by
  apply bool_ext
  rw [Rule30FirstWrap.stageGate_iff,Rule30FirstWrap.stageGate_iff]
  have shift (i:Nat) (h:i<k) :
      front x ((2*i+1:Nat):Int) (t+2^r+i)=front x ((2*i+1:Nat):Int) (t+i) := by
    rw [show t+2^r+i=(t+i)+2^r by omega]
    exact before_record x ux seed _ _ _ (by rw [even];omega)
  exact ⟨fun yes i hi=>(shift i hi).symm.trans (yes i hi),
    fun yes i hi=>(shift i hi).trans (yes i hi)⟩

/-- Signed first-wrap gates at every actual even record complement their value;
failed gates have the integer value zero on both lifts. -/
theorem even_stage_sign (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (r k : Nat) (even : record x (2^r)=2*k) (t : Nat) :
    signedStage x (t+2^r) k= -signedStage x t k := by
  apply Rule30FirstWrap.opposite_stage _ _ _ (even_gate_repeats x ux seed r k even)
  intro t
  simpa only [even] using record_flip x ux seed (2^r) (Nat.two_pow_pos r) t

/-- The signed statistic records the genuine first-wrap sign at each even record and zero at an odd record. -/
def signedRecord (x : Nat → Int → Bool) (r t:Nat) : Int :=
  let e:=record x (2^r)
  if e=2*(e/2) then signedStage x t (e/2) else 0

theorem signedRecord_anti (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (r t : Nat) :
    signedRecord x r (t+2^r)= -signedRecord x r t := by
  simp only [signedRecord]
  split
  · exact even_stage_sign x ux seed _ _ ‹_› _
  · rfl

theorem signedRecord_square_le_one (x : Nat → Int → Bool) (r t:Nat) :
    signedRecord x r t*signedRecord x r t≤1 := by
  simp only [signedRecord]
  split
  · unfold signedStage
    split
    · unfold Rule30FirstWrap.sign
      split <;> decide
    · decide
  · decide

end Rule30SingletonPhase
#print axioms Rule30SingletonPhase.every_record_pattern_once
#print axioms Rule30SingletonPhase.even_gate_repeats
#print axioms Rule30SingletonPhase.even_stage_sign
#print axioms Rule30SingletonPhase.signedRecord_anti
#print axioms Rule30SingletonPhase.signedRecord_square_le_one
