prelude
import DiagonalReturn

namespace Rule30SectionPulse
open Rule30PairSeparation (RuleLaw)
open Rule30DiagonalReturn (Profile step run even same profile)
open Rule30PairedRecords (Agrees)

private theorem first_black (p : Profile) (j : Nat)
    (source : p.1 j=true ∨ p.2 j=true) (white : p.1 (j+1)=false) :
    (step p).1 (j+1)=true := by
  change (p.1 (j+1) ^^ (p.2 j || p.1 j))=true
  rcases source with h|h <;> simp [white,h]

private theorem stay_white (p : Profile) (j : Nat)
    (old : p.1 j=false ∧ p.2 j=false) (site : p.1 (j+1)=false ∧ p.2 (j+1)=false) :
    (step p).1 (j+1)=false ∧ (step p).2 (j+1)=false := by
  simp [step,Rule30DiagonalReturn.newOdd,Rule30DiagonalReturn.newEven,old.1,old.2,site.1,site.2]

/-- A nonwhite source reaches the first track on the leading diagonal through
a blank interval, independently of the second bit at the terminal site. -/
theorem lead (n j : Nat) (p : Profile) (source : p.1 j=true ∨ p.2 j=true)
    (blank : ∀i,j<i→i<j+(n+1)→p.1 i=false ∧ p.2 i=false)
    (endwhite : p.1 (j+(n+1))=false) :
    (run (n+1) p).1 (j+(n+1))=true := by
  induction n generalizing j p with
  | zero=>exact first_black p j source endwhite
  | succ n ih=>
    have newSource:(step p).1 (j+1)=true := first_black p j source ((blank (j+1) (by omega) (by omega)).1)
    have inside (i : Nat) (lo:j+1<i) (hi:i<j+1+(n+1)) :
        (step p).1 i=false ∧ (step p).2 i=false := by
      cases i with
      | zero=>omega
      | succ i=>exact stay_white p i (blank i (by omega) (by omega)) (blank (i+1) (by omega) (by omega))
    have old:=blank (j+(n+1)) (by omega) (by omega)
    have final: (step p).1 (j+1+(n+1))=false:=by
      rw [show j+1+(n+1)=j+(n+1)+1 by omega]
      change (p.1 (j+(n+1)+1) ^^ (p.2 (j+(n+1)) || p.1 (j+(n+1))))=false
      rw [old.1,old.2,show p.1 (j+(n+1)+1)=false by exact endwhite]
      rfl
    simpa only [run,show j+1+(n+1)=j+(n+1+1) by omega] using
      (ih (j+1) (step p) (Or.inl newSource) inside final)

theorem return_gap (v : Nat→Bool) (n j : Nat) (src : v j=true)
    (returns : (run (n+1) (fun _=>false,v)).1 (j+(n+1))=false) :
    ∃i,j<i ∧ i<j+(n+1) ∧ v i=true := by
  apply Classical.byContradiction
  intro no
  have quiet (i : Nat) (lo:j<i) (hi:i<j+(n+1)) : v i=false:=by
    cases e:v i
    · rfl
    · exact False.elim (no ⟨i,lo,hi,e⟩)
  have hit:=lead n j (fun _=>false,v) (Or.inr src) (fun i lo hi=>⟨rfl,quiet i lo hi⟩) rfl
  exact Bool.noConfusion (hit.symm.trans returns)

/-- Every true singleton pair at lag d forces the later even diagonal to have
another black strictly within d positions after each eligible black site. -/
theorem pair_gap (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (m n j : Nat) (age : j+(n+1)≤m+1)
    (left : Agrees x (m+1)) (right : Agrees x (m+(n+1)+1))
    (src : even x (m+(n+1)) j=true) :
    ∃i,j<i ∧ i<j+(n+1) ∧ even x (m+(n+1)) i=true := by
  let d:=n+1
  let k:=j+d
  let v:=even x (m+d)
  have eq:same k (fun _=>false,v) (profile x (m+d)):=by
    intro i hi
    exact ⟨(Rule30DiagonalReturn.white x ux seed (m+d) i (by omega) right).symm,rfl⟩
  have out:=Rule30DiagonalReturn.locality k d _ _ eq
  rw [Rule30DiagonalReturn.travel x ux seed] at out
  have ret:=((out k (Nat.le_refl k)).1).trans
    (Rule30DiagonalReturn.white x ux seed m k age left)
  exact return_gap v n j src ret

end Rule30SectionPulse
#print axioms Rule30SectionPulse.lead
#print axioms Rule30SectionPulse.return_gap
#print axioms Rule30SectionPulse.pair_gap
