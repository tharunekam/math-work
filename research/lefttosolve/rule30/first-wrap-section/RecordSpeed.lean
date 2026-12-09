prelude
import Init.Omega

namespace Rule30RecordSpeed

/-- A rational quantifier formulation of liminf (e r/r) at most two. -/
def slow (e : Nat → Nat) : Prop :=
  ∀ L cut : Nat, ∃ r, cut ≤ r ∧ L * e r ≤ (2*L+1)*r

private theorem span (e : Nat→Nat) (a : Nat)
    (step : ∀r, a≤r → e r+2≤e (r+1)) (r : Nat) (base:a≤r) (l : Nat) :
    e r+2*l≤e (r+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have next:=step (r+l) (by omega)
    rw [Nat.mul_succ 2 l]
    simp only [Nat.add_assoc] at next ⊢
    omega

/-- In an even tail, a block of L strides whose gain is 2L is a run of exact
two-site strides. If every block fails this test it gains at least 2L+2. -/
theorem runs_of_slow (e : Nat→Nat) (inc : ∀r,e r<e (r+1))
    (a : Nat) (even : ∀r,a≤r→e r%2=0) (rate : slow e) :
    ∀L,∃r z,a≤r ∧ ∀j,j<L→e (r+j)=2*(z+j) := by
  intro L
  by_cases zero:L=0
  · subst L;exact ⟨a,0,Nat.le_refl _,fun j h=>False.elim (by omega)⟩
  have step (r : Nat) (h:a≤r) : e r+2≤e (r+1) := by
    have i:=inc r
    have e0:=even r h
    have e1:=even (r+1) (by omega)
    omega
  apply Classical.byContradiction
  intro no
  have block (r : Nat) (h:a≤r) : e r+2*L+2≤e (r+L) := by
    have low:=span e a step r h L
    have e0:=even r h
    have e1:=even (r+L) (by omega)
    by_cases eq:e (r+L)=e r+2*L
    · exfalso;apply no
      refine ⟨r,e r/2,h,?_⟩
      intro j short
      have left:=span e a step r h j
      have right:=span e a step (r+j) (by omega) (L-j)
      rw [show r+j+(L-j)=r+L by omega] at right
      rw [Nat.mul_add]
      omega
    · omega
  have blocks (q : Nat) : q*(2*L+2)≤e (a+q*L) := by
    induction q with
    | zero=>simp
    | succ q ih=>
      have w:=block (a+q*L) (by omega)
      rw [Nat.succ_mul q (2*L+2),Nat.succ_mul q L,←Nat.add_assoc a (q*L) L]
      omega
  let c:=(2*L+2)*(a+L)
  obtain ⟨r,large,upper⟩:=rate L (c+a+1)
  let q:=(r-a)/L
  let b:=(r-a)%L
  have split:q*L+b=r-a:=by
    dsimp [q,b];rw [Nat.mul_comm];exact Nat.div_add_mod _ _
  have small:b<L:=Nat.mod_lt _ (by omega)
  have eq:a+q*L+b=r:=by omega
  have h:=span e a step (a+q*L) (by omega) b
  rw [eq] at h
  have lower:q*(2*L+2)≤e r:=Nat.le_trans (blocks q) (by omega)
  have alloc:r≤q*L+(a+L):=by omega
  have scaled:=Nat.mul_le_mul_left (2*L+2) alloc
  rw [Nat.mul_add] at scaled
  have bound:=Nat.mul_le_mul_left L lower
  have same:(2*L+2)*(q*L)=L*(q*(2*L+2)):=by simp only [Nat.mul_comm,Nat.mul_assoc]
  rw [same] at scaled
  change (2*L+2)*r≤L*(q*(2*L+2))+c at scaled
  rw [Nat.add_mul,Nat.one_mul] at upper
  rw [Nat.add_mul] at scaled
  omega

end Rule30RecordSpeed
#print axioms Rule30RecordSpeed.runs_of_slow
