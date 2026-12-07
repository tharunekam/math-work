prelude
import WhiteProfile
import PeriodicPatch

/-! The left template is David Condrey’s Rule 30 white-center fiber. The
preexisting finite reverse reconstruction is in WhiteProfile. Here the
forward update gives both directions for every finite time horizon. -/
namespace Rule30WhiteFiber
open Rule30WhiteProfile (rule pattern retreat FrontState)
open Rule30PairSeparation (RuleLaw)

private theorem center_off (d : Nat) (hd:0<d) : pattern d 1=false := by
  simp [pattern,show 0≠d by omega]

private theorem involute (a b : Bool) : ((a ^^ b) ^^ b)=a := by
  cases a <;> cases b <;> rfl

private theorem advance (x : Nat→Int→Bool) (law : RuleLaw x) (a d n : Nat)
    (hd:0<d) (front:FrontState (fun j:Nat=>x a (j:Int)) d)
    (same:∀m:Nat,m<n→x a (-(m:Int))=pattern d (m+1)) (i : Nat) (hi:i+1<n) :
    x (a+1) (-(i:Int))=pattern (retreat d) (i+1) := by
  have east : x a (-(i:Int)+1)=pattern d i := by
    cases i with
    | zero =>
      by_cases h:d=1
      · subst d;simpa [pattern] using front.2
      · simpa [pattern,h] using front.1 1 (by omega)
    | succ k =>
      have old:=same k (by omega)
      simpa only [show -((k+1:Nat):Int)+1= -(k:Int) by omega] using old
  rw [law,show -(i:Int)-1= -((i+1:Nat):Int) by omega,same (i+1) hi,
    same i (by omega),east,Rule30WhiteProfile.pattern_step d i hd]
  exact involute _ _

theorem sufficient (x : Nat→Int→Bool) (law : RuleLaw x) (a d n : Nat) (hd:0<d)
    (front:FrontState (fun j:Nat=>x a (j:Int)) d)
    (same:∀m:Nat,m<n→x a (-(m:Int))=pattern d (m+1)) :
    ∀k:Nat,k<n→x (a+k) 0=false := by
  induction n generalizing a d with
  | zero => intro k hk;omega
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simpa using front.1 0 hd
    | succ k =>
      have hd':0<retreat d := by unfold retreat;split <;> omega
      have later (i:Nat) (hi:i<n) := advance x law a d (n+1) hd front same i (by omega)
      have newzero:=later 0 (by omega)
      change x (a+1) 0=pattern (retreat d) 1 at newzero
      rw [center_off _ hd'] at newzero
      have next:FrontState (fun j:Nat=>x (a+1) (j:Int)) (retreat d) := by
        apply Rule30WhiteProfile.front_step hd front _ newzero
        intro j
        unfold rule
        simpa only [show ((j+1:Nat):Int)-1=(j:Int) by omega,
          show ((j+1:Nat):Int)+1=((j+2:Nat):Int) by omega] using law a ((j+1:Nat):Int)
      have val:=ih (a+1) (retreat d) hd' next later k (by omega)
      rwa [show a+1+k=a+(k+1) by omega] at val

theorem white_iff (x : Nat→Int→Bool) (law : RuleLaw x) (a d n : Nat) (hd:0<d)
    (front:FrontState (fun j:Nat=>x a (j:Int)) d) :
    (∀k:Nat,k<n→x (a+k) 0=false) ↔ (∀m:Nat,m<n→x a (-(m:Int))=pattern d (m+1)) :=
  ⟨fun zs m hm=>Rule30WhiteProfile.forced_initial x law hd front zs m hm,
    sufficient x law a d n hd front⟩

/-- The first future black observation is precisely the first westward
mismatch in the current spatial row, measured from the center. -/
theorem first_black_iff (x : Nat→Int→Bool) (law : RuleLaw x) (a d h : Nat) (hd:0<d)
    (front:FrontState (fun j:Nat=>x a (j:Int)) d) :
    ((∀k:Nat,k<h→x (a+k) 0=false) ∧ x (a+h) 0=true) ↔
    ((∀m:Nat,m<h→x a (-(m:Int))=pattern d (m+1)) ∧ x a (-(h:Int))≠pattern d (h+1)) := by
  have pre:=white_iff x law a d h hd front
  have next:=white_iff x law a d (h+1) hd front
  constructor
  · intro ⟨past,hit⟩
    refine ⟨pre.mp past,?_⟩
    intro match_
    have all_:=next.mpr (fun m hm=>by
      by_cases eq:m=h
      · rwa [eq]
      · exact pre.mp past m (by omega))
    exact Bool.noConfusion (hit.symm.trans (all_ h (by omega)))
  · intro ⟨same,diff⟩
    have past:=pre.mpr same
    refine ⟨past,?_⟩
    cases bit:x (a+h) 0 with
    | true => rfl
    | false =>
      have all_:=next.mp (fun k hk=>by
        by_cases eq:k=h
        · rwa [eq]
        · exact past k (by omega))
      exact False.elim (diff (all_ h (by omega)))

end Rule30WhiteFiber
#print axioms Rule30WhiteFiber.sufficient
#print axioms Rule30WhiteFiber.white_iff
#print axioms Rule30WhiteFiber.first_black_iff
