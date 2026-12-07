prelude
import TriangularSampling
import PhaseHalving

namespace Rule30DyadicCoordinates
open Rule30FirstWrap (front front_tick)
open Rule30PairSeparation (RuleLaw)
open Rule30FrontSampling (Word)

/-- First true position, returning the last position when the entire prefix is false. -/
def first (test : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if test (first test n) then first test n else n+1

private theorem first_spec (test : Nat → Bool) (n : Nat) :
    first test n ≤ n ∧ (∀ i < first test n, test i=false) ∧
      (∀ i ≤ n, test i=true → test (first test n)=true) := by
  induction n with
  | zero =>
    refine ⟨Nat.le_refl _,fun i hi=>by simp [first] at hi,?_⟩
    intro i hi hit; have eq:i=0:=by omega
    subst i; exact hit
  | succ n ih =>
    by_cases h:test (first test n)=true
    · rw [first,if_pos h]
      exact ⟨by omega,ih.2.1,fun _ _ _=>h⟩
    · rw [first,if_neg h]
      refine ⟨Nat.le_refl _,?_,?_⟩
      · intro i hi
        cases bi:test i
        · rfl
        · exact False.elim (h (ih.2.2 i (by omega) bi))
      · intro i hi bi
        by_cases same:i=n+1
        · simpa only [same] using bi
        · exact False.elim (h (ih.2.2 i (by omega) bi))

def shiftDiff (x : Nat → Int → Bool) (p j : Nat) : Bool :=
  front x (j:Int) p != front x (j:Int) 0

/-- First right-front site at which the singleton fails to return after p steps. -/
def record (x : Nat → Int → Bool) (p : Nat) : Nat := first (shiftDiff x p) (2*p)

private theorem end_diff (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (p : Nat) (positive : 0<p) :
    shiftDiff x p (2*p)=true := by
  have hit:=Rule30FirstArrival.right_corner x ux 0 p (-(p:Int))
    (by rw [seed];simp;omega) (fun z lo hi=>by rw [seed];simp [show z≠0 by omega])
  simp only [Nat.zero_add] at hit
  simp only [shiftDiff,front,show (p:Int)-((2*p:Nat):Int)= -(p:Int) by omega,hit,seed]
  simp; omega

theorem record_diff (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (p : Nat) (positive : 0<p) :
    shiftDiff x p (record x p)=true :=
  (first_spec (shiftDiff x p) (2*p)).2.2 _ (Nat.le_refl _) (end_diff x ux seed p positive)

private theorem exterior (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (j : Int) (negative : j<0) (t : Nat) :
    front x j t=false := by
  have void:=Rule30FirstArrival.empty_cone x ux 0 t ((t:Int)-j)
    (fun z lo hi=>by rw [seed];simp [show z≠0 by omega])
  simpa only [front,Nat.zero_add] using void

theorem before_record (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (p t : Nat) (j : Int) (prior : j<(record x p:Int)) :
    front x j (t+p)=front x j t := by
  induction t generalizing j with
  | zero =>
    rw [Nat.zero_add]
    by_cases neg:j<0
    · rw [exterior x ux seed j neg,exterior x ux seed j neg]
    · have eq:(j.toNat:Int)=j:=by omega
      have h:shiftDiff x p j.toNat=false:=(first_spec (shiftDiff x p) (2*p)).2.1 _ (by change j.toNat < record x p; omega)
      unfold shiftDiff at h
      rw [eq] at h
      cases a:front x j p <;> cases b:front x j 0 <;> simp_all
  | succ t ih =>
    rw [show t+1+p=(t+p)+1 by omega,front_tick x ux,front_tick x ux,
      ih j prior,ih (j-1) (by omega),ih (j-2) (by omega)]

/-- The record site complements at every phase, even with an arbitrary observation delay. -/
theorem record_flip (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (p : Nat) (positive : 0<p) (t : Nat) :
    front x (record x p:Int) (t+p) = !front x (record x p:Int) t := by
  let j:Int:=record x p
  have h:=Rule30WrapPhase.lag_constant (front x j)
    (fun a=>front x (j-1) a || front x (j-2) a) p (front_tick x ux j)
    (fun a=>by rw [before_record x ux seed p a (j-1) (by dsimp [j];omega),
        before_record x ux seed p a (j-2) (by dsimp [j];omega)]) t
  have diff:=record_diff x ux seed p positive
  change (front x j p != front x j 0)=true at diff
  change front x j (t+p) = !front x j t
  cases a:front x j (t+p) <;> cases b:front x j t <;> cases c:front x j p <;> cases d:front x j 0 <;>
    simp_all

theorem record_strict (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (p : Nat) (positive : 0<p) :
    record x p < record x (p+p) := by
  let v:=record x (p+p)
  have change_:=record_diff x ux seed (p+p) (by omega)
  change (front x (v:Int) (p+p) != front x (v:Int) 0)=true at change_
  by_cases early:v<record x p
  · have a:=before_record x ux seed p p (v:Int) (by omega)
    have b:=before_record x ux seed p 0 (v:Int) (by omega)
    simp only [Nat.zero_add] at b
    simp [a,b] at change_
  · by_cases eq:v=record x p
    · rw [eq,record_flip x ux seed p positive p] at change_
      have b:=record_flip x ux seed p positive 0
      simp only [Nat.zero_add] at b
      simp [b] at change_
    · change record x p<v
      omega

end Rule30DyadicCoordinates
#print axioms Rule30DyadicCoordinates.record_diff
#print axioms Rule30DyadicCoordinates.before_record
#print axioms Rule30DyadicCoordinates.record_flip
#print axioms Rule30DyadicCoordinates.record_strict
