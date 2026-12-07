prelude
import DyadicCoordinates
import RightFrontCriterion

namespace Rule30PairedRecords
open Rule30PairSeparation (RuleLaw)
open Rule30FirstWrap (front front_tick)
open Rule30DyadicCoordinates (record record_flip before_record)

def parity (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => parity f n ^^ f n

private theorem rearrange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem parity_sum (f g : Nat → Bool) (d : Nat) :
    parity (fun i => f i ^^ g i) d = (parity f d ^^ parity g d) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [parity,ih]; exact rearrange _ _ _ _

private theorem endpoint_step (a b c : Bool) : (a ^^ b ^^ c) = ((a ^^ c) ^^ b) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The parity of the forcing at one column over the interval between the two ray tests. -/
def charge (x : Nat → Int → Bool) (e m d : Nat) : Bool :=
  parity (fun i => front x (e:Int) (m+e/2+i) || front x ((e:Int)-1) (m+e/2+i)) d

/-- The old-phase observable is the parity of whites one column before the record. -/
def active (x : Nat → Int → Bool) (e m d : Nat) : Bool :=
  parity (fun i => !(front x ((e:Int)-1) (m+e/2+i))) d

theorem endpoints (x : Nat → Int → Bool) (ux : RuleLaw x) (e m d : Nat) :
    (front x ((e:Int)+1) (m+e/2+d) ^^ front x ((e:Int)+1) (m+e/2)) = charge x e m d := by
  induction d with
  | zero => simp [charge,parity]
  | succ d ih =>
    rw [show m+e/2+(d+1)=(m+e/2+d)+1 by omega,front_tick x ux]
    rw [endpoint_step,ih]
    simp only [charge, parity, show (e:Int)+1-1=e by omega, show (e:Int)+1-2=(e:Int)-1 by omega]

theorem active_old_phase (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (p m d : Nat) :
    active x (record x p) (m+p) d=active x (record x p) m d := by
  unfold active
  apply congrArg (fun f => parity f d)
  funext i
  rw [show m+p+record x p/2+i=(m+record x p/2+i)+p by omega,
    before_record x ux seed p (m+record x p/2+i) ((record x p:Int)-1) (by omega)]

private theorem flip_or (a b : Bool) : ((!a) || b) = ((a || b) ^^ (!b)) := by
  cases a <;> cases b <;> rfl

/-- Lifting a half-size by the old period flips the paired test precisely at active nodes. -/
theorem charge_lift (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (p m d : Nat) (pos : 0<p) :
    charge x (record x p) (m+p) d = (charge x (record x p) m d ^^ active x (record x p) m d) := by
  unfold charge active
  rw [←parity_sum]
  apply congrArg (fun f => parity f d)
  funext i
  rw [show m+p+record x p/2+i=(m+record x p/2+i)+p by omega,
    record_flip x ux seed p pos, before_record x ux seed p (m+record x p/2+i) ((record x p:Int)-1) (by omega)]
  exact flip_or _ _

def Agrees (x : Nat → Int → Bool) (m : Nat) : Prop :=
  x (2*m) 0=Rule30RingCount.ringRow (Rule30FirstWrap.singleWord (2*m)) (2*m) 0

/-- Two true ring agreements imply that the intervening forcing on each tested odd ray has even parity. -/
theorem pair_forces_zero (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (e m d : Nat) (even : e%2=0) (age : e/2<m)
    (left : Agrees x m) (right : Agrees x (m+d)) : charge x e m d=false := by
  let i:=e/2
  have first:=((Rule30FirstWrap.even_character x ux seed m (by omega)).mp left) i age
  have second:=((Rule30FirstWrap.even_character x ux seed (m+d) (by omega)).mp right) i (by dsimp [i];omega)
  have castj: ((2*i+1:Nat):Int)=(e:Int)+1 := by dsimp [i];omega
  rw [castj] at first second
  rw [←endpoints x ux,show m+e/2+d=m+d+i by dsimp [i];omega,second,first]
  rfl

/-- Four agreements on an additive rectangle preclude an active even record at its period. -/
theorem four_agreements (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (p m d : Nat) (pos : 0<p)
    (even : record x p%2=0) (age : record x p/2<m)
    (one : Agrees x m) (two : Agrees x (m+d)) (three : Agrees x (m+p))
    (four : Agrees x (m+p+d)) : active x (record x p) m d=false := by
  have a:=pair_forces_zero x ux seed (record x p) m d even age one two
  have b:=pair_forces_zero x ux seed (record x p) (m+p) d even (by omega) three four
  rw [charge_lift x ux seed p m d pos,a] at b
  simpa using b

end Rule30PairedRecords
#print axioms Rule30PairedRecords.endpoints
#print axioms Rule30PairedRecords.active_old_phase
#print axioms Rule30PairedRecords.charge_lift
#print axioms Rule30PairedRecords.pair_forces_zero
#print axioms Rule30PairedRecords.four_agreements
