prelude
import TriangularSampling

namespace Rule30RecordSampling
open Rule30FrontSampling (Word)

/-- Coordinate j changes sign at exactly the half-turn 2^j. -/
def Complements (bit : Nat → Nat → Bool) : Prop :=
  ∀ j t, bit j (t+2^j)= !bit j t

def readings (bit : Nat → Nat → Bool) : (r : Nat) → Nat → Word r
  | 0, _ => ()
  | r+1, t => (readings bit r t,bit r t)

/-- Reconstruct the unique phase by adjoining its next binary digit. -/
def phase (bit : Nat → Nat → Bool) : (r : Nat) → Word r → Nat
  | 0, _ => 0
  | r+1, (w,b) =>
    let t:=phase bit r w
    if bit r t=b then t else t+2^r

private theorem doubling (r : Nat) : 2^(r+1)=2^r+2^r := by rw [Nat.pow_succ];omega

theorem repeat_readings (bit : Nat → Nat → Bool) (flip : Complements bit) (r t : Nat) :
    readings bit r (t+2^r)=readings bit r t := by
  induction r generalizing t with
  | zero=>rfl
  | succ r ih =>
    rw [doubling,show t+(2^r+2^r)=(t+2^r)+2^r by omega]
    simp only [readings,ih,flip r (t+2^r),flip r t,Bool.not_not]
    rfl

theorem phase_lt (bit : Nat → Nat → Bool) (r : Nat) (w : Word r) :
    phase bit r w < 2^r := by
  induction r with
  | zero=>exact Nat.zero_lt_succ 0
  | succ r ih =>
    rcases w with ⟨v,b⟩
    have lt:=ih v
    rw [phase,doubling];split <;> omega

private theorem opposite_eq {a b:Bool} (diff:a≠b) : (!a)=b := by cases a <;> cases b <;> simp_all

theorem readings_phase (bit : Nat → Nat → Bool) (flip : Complements bit) (r : Nat) (w : Word r) :
    readings bit r (phase bit r w)=w := by
  induction r with
  | zero=>cases w;rfl
  | succ r ih =>
    rcases w with ⟨v,b⟩
    by_cases eq:bit r (phase bit r v)=b
    · rw [phase,if_pos eq,readings,ih,eq]
    · rw [phase,if_neg eq,readings,repeat_readings bit flip,ih,flip r _,opposite_eq eq]

theorem phase_readings (bit : Nat → Nat → Bool) (flip : Complements bit)
    (r t : Nat) (bound : t<2^r) : phase bit r (readings bit r t)=t := by
  induction r generalizing t with
  | zero=>change 0=t; change t<1 at bound; omega
  | succ r ih =>
    by_cases lo:t<2^r
    · rw [readings,phase,ih t lo,if_pos rfl]
    · let u:=t-2^r
      have total:=doubling r
      have lower:u<2^r:=by dsimp [u];omega
      have repr:t=u+2^r:=by dsimp [u];omega
      rw [repr]
      rw [readings,phase,repeat_readings bit flip,ih u lower,flip r u]
      cases bit r u <;> rfl

/-- Every complete pattern occurs at exactly one phase in the stated period. -/
theorem unique_phase (bit : Nat → Nat → Bool) (flip : Complements bit)
    (r : Nat) (w : Word r) :
    ∃ t, t<2^r ∧ readings bit r t=w ∧ ∀ u, u<2^r → readings bit r u=w → u=t := by
  refine ⟨phase bit r w,phase_lt bit r w,readings_phase bit flip r w,?_⟩
  intro u small eq
  rw [←eq,phase_readings bit flip r u small]

end Rule30RecordSampling
#print axioms Rule30RecordSampling.repeat_readings
#print axioms Rule30RecordSampling.phase_lt
#print axioms Rule30RecordSampling.readings_phase
#print axioms Rule30RecordSampling.phase_readings
#print axioms Rule30RecordSampling.unique_phase
