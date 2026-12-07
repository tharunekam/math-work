prelude
import DiagonalReturn

/-! Independent formalization of the singleton edge-run law of Eric Rowland,
    Local Nested Structure in Rule 30, Complex Systems 16 (2006), 239–258.
    The last theorem applies that law to the growing first-wrap agreement. -/
namespace Rule30EdgeRuns
open Rule30PairSeparation (RuleLaw)
open Rule30FirstWrap (front front_tick outer)
open Rule30DyadicCoordinates (record before_record record_diff record_flip)

def edgeBlock (x : Nat → Int → Bool) (t length : Nat) : Prop :=
  (∀ j : Nat, j < length → front x (j:Int) t = true) ∧ front x (length:Int) t = false

private theorem initial_off (x : Nat → Int → Bool) (seed : ∀ z:Int, x 0 z = decide (z=0))
    (j : Nat) (pos : 0<j) : front x (j:Int) 0=false := by
  simp [front,seed,show -(j:Int)≠0 by omega]

/-- One spatial inversion computes the length of the solid black right edge
at an arbitrary time from the very first failed return site one tick later. -/
theorem predecessor (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀ z:Int, x 0 z=decide (z=0)) (t : Nat) :
    edgeBlock x t (record x (t+1)) := by
  let e:=record x (t+1)
  have diff:=record_diff x ux seed (t+1) (by omega)
  change (front x (e:Int) (t+1) != front x (e:Int) 0)=true at diff
  have pos : 0<e := by
    by_cases he:e=0
    · rw [he] at diff
      change (front x 0 (t+1) != front x 0 0)=true at diff
      rw [outer x ux seed (t+1),outer x ux seed 0] at diff
      exact Bool.noConfusion diff
    · omega
  have allBlack (j:Nat) (hj:j<e) : front x (j:Int) t=true := by
    induction j with
    | zero=>exact outer x ux seed t
    | succ j ih=>
      have old:=before_record x ux seed (t+1) 0 ((j+1:Nat):Int) (by change ((j+1:Nat):Int)<(e:Int);omega)
      rw [Nat.zero_add,initial_off x seed _ (by omega)] at old
      rw [front_tick x ux,show ((j+1:Nat):Int)-1=(j:Int) by omega,ih (by omega),Bool.true_or] at old
      cases h:front x ((j+1:Nat):Int) t <;> simp_all
  have parent : front x ((e-1:Nat):Int) t=true:=allBlack _ (by omega)
  have white:=initial_off x seed e pos
  rw [white,front_tick x ux,show (e:Int)-1=((e-1:Nat):Int) by omega,parent,Bool.true_or] at diff
  refine ⟨allBlack,?_⟩
  cases h:front x (e:Int) t <;> simp_all

private theorem repeated {f:Nat→Bool} {p:Nat} (per:∀t,f (t+p)=f t) (t q:Nat) :
    f (t+q*p)=f t := by
  induction q with
  | zero=>simp
  | succ q ih=>rw [Nat.succ_mul,←Nat.add_assoc,per,ih]

/-- For every p, the complete black run repeats at times p-1,3p-1,5p-1,...
Taking p to be the exact power of two dividing t+1 gives every integer time. -/
theorem odd_multiples (x : Nat→Int→Bool) (ux : RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (p q:Nat) (hp:0<p) :
    edgeBlock x (p-1+q*(p+p)) (record x p) := by
  have base:=predecessor x ux seed (p-1)
  rw [show p-1+1=p by omega] at base
  constructor
  · intro j hi
    have one (t:Nat):front x (j:Int) (t+p)=front x (j:Int) t:=
      before_record x ux seed p t (j:Int) (by omega)
    have two (t:Nat):front x (j:Int) (t+(p+p))=front x (j:Int) t:=by
      rw [←Nat.add_assoc,one,one]
    exact (repeated two (p-1) q).trans (base.1 j hi)
  · have two (t:Nat):front x (record x p:Int) (t+(p+p))=front x (record x p:Int) t:=by
      rw [←Nat.add_assoc,record_flip x ux seed p hp,record_flip x ux seed p hp,Bool.not_not]
    exact (repeated two (p-1) q).trans base.2

/-- The periodic predecessor at every multiple of p has a black prefix of this
length, even when its next inward bit need not yet be white. -/
theorem multiple_prefix (x : Nat→Int→Bool) (ux : RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (p q j:Nat) (hp:0<p) (early:j<record x p) :
    front x (j:Int) (p-1+q*p)=true := by
  have base:=predecessor x ux seed (p-1)
  rw [show p-1+1=p by omega] at base
  have one (t:Nat):front x (j:Int) (t+p)=front x (j:Int) t:=
    before_record x ux seed p t (j:Int) (by omega)
  exact (repeated one (p-1) q).trans (base.1 j early)

/-- A positive residue within the available black prefix obstructs the actual
first-wrap agreement, with the exact growing half-size condition explicit. -/
theorem forbids (x : Nat→Int→Bool) (ux : RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (m h p q:Nat) (hp:0<p) (positive:0<h) (age:h≤m+1) (reach:2*h≤record x p)
    (phase:m+h=p-1+q*p) : ¬Rule30PairedRecords.Agrees x (m+1) := by
  intro agree
  have w:=Rule30DiagonalReturn.white x ux seed m h age agree
  unfold Rule30DiagonalReturn.odd at w
  rw [phase,show ((2*h:Nat):Int)-1=((2*h-1:Nat):Int) by omega] at w
  have b:=multiple_prefix x ux seed p q (2*h-1) hp (by omega)
  exact Bool.noConfusion (w.symm.trans b)

end Rule30EdgeRuns
#print axioms Rule30EdgeRuns.predecessor
#print axioms Rule30EdgeRuns.odd_multiples
#print axioms Rule30EdgeRuns.multiple_prefix
#print axioms Rule30EdgeRuns.forbids
