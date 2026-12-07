import Mathlib.Data.Fintype.Card
import W51ForcedPrefixes

namespace W51.MixedObservations
open W51.ForcedHalf (simulate simulate_evolves first_of_mismatch first_observation)
open W51.ForcedPrefixes (pad)

abbrev Row (h : Nat) := Fin h → Bool
abbrev Protocol (h : Nat) := Fin h → Row h → Nat → Bool

def Nonanticipating {h : Nat} (selectDrive : Protocol h) :=
  ∀ i a b, (∀ j : Fin h,j.val<i.val → a j=b j) → selectDrive i a=selectDrive i b

def observation {h : Nat} (selectDrive : Protocol h) (a : Row h) (i : Fin h) :=
  simulate (selectDrive i a) (pad a) i.val 0

/-- Each age may use a separate driver selected using only earlier sites.
The first discrepant input still flips the observation at its own age. -/
theorem bijective {h : Nat} (selectDrive : Protocol h) (causal : Nonanticipating selectDrive) :
    Function.Bijective (observation selectDrive) := by
  classical
  apply Finite.injective_iff_bijective.mp
  intro a b equal
  funext j
  by_contra differs
  have distinct : pad a j.val≠pad b j.val := by
    simpa only [pad,dif_pos j.isLt] using differs
  obtain ⟨d,le,first⟩ := first_of_mismatch (pad a) (pad b) j.val distinct
  let i : Fin h := ⟨d,by have hj := j.isLt; omega⟩
  have same : selectDrive i a=selectDrive i b := causal i a b (by
    intro k hk
    have e := first.1 k.val hk
    simpa only [pad,dif_pos k.isLt] using e)
  have gap := (first_observation (simulate_evolves (selectDrive i b) (pad a))
    (simulate_evolves (selectDrive i b) (pad b)) d 0 first).2
  have agreement := congrFun equal i
  change simulate (selectDrive i a) (pad a) d 0=simulate (selectDrive i b) (pad b) d 0 at agreement
  rw [same] at agreement
  exact gap (by simpa only [Nat.zero_add] using agreement)

theorem prescribed {h : Nat} (selectDrive : Protocol h) (causal : Nonanticipating selectDrive)
    (target : Row h) : ∃! a : Row h, observation selectDrive a=target := by
  obtain ⟨injective,surjective⟩ := bijective selectDrive causal
  obtain ⟨a,found⟩ := surjective target
  exact ⟨a,found,fun b hb => injective (hb.trans found.symm)⟩

def Avoids {h : Nat} (w : Nat → Bool) (a : Row h) :=
  ∀ i : Fin h,w i.val=true → simulate w (pad a) i.val 0≠w (i.val+1)

private theorem opposite (b c : Bool) : b≠c ↔ b=(!c) := by cases b <;> cases c <;> decide

/-- For a word and its complement, exactly one of their two experiments
is active at each time, so there is exactly one common surviving initial row. -/
theorem complementary (h : Nat) (w : Nat → Bool) :
    ∃! a : Row h, Avoids w a ∧ Avoids (fun t => !w t) a := by
  let other (t : Nat) := !w t
  let selected (i : Fin h) := if w i.val then w else other
  let pick : Protocol h := fun i _ => selected i
  let target (i : Fin h) := !(selected i (i.val+1))
  have causal : Nonanticipating pick := fun _ _ _ _ => rfl
  have condition (a : Row h) :
      Avoids w a ∧ Avoids other a ↔ observation pick a=target := by
    constructor
    · intro legal
      funext i
      cases tint : w i.val with
      | false =>
        have on : other i.val=true := by simp only [other,tint,Bool.not_false]
        have e := (opposite _ _).mp (legal.2 i on)
        simpa only [observation,pick,target,selected,tint,Bool.false_eq_true,if_false] using e
      | true =>
        have e := (opposite _ _).mp (legal.1 i tint)
        simpa only [observation,pick,target,selected,tint,if_true] using e
    · intro encoded
      constructor
      · intro i tint
        apply (opposite _ _).mpr
        simpa only [observation,pick,target,selected,tint,if_true] using congrFun encoded i
      · intro i tint
        have off : w i.val=false := by
          change (!w i.val)=true at tint
          cases hx : w i.val <;> simp_all
        apply (opposite _ _).mpr
        simpa only [observation,pick,target,selected,off,Bool.false_eq_true,if_false] using congrFun encoded i
  obtain ⟨a,found,unique⟩ := prescribed pick causal target
  exact ⟨a,(condition a).mpr found,fun b hb => unique b ((condition b).mp hb)⟩

#print axioms bijective
#print axioms prescribed
#print axioms complementary
end W51.MixedObservations
