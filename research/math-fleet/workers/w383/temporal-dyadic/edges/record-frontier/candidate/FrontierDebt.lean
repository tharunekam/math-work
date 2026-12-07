prelude
import PinnedFrontier

namespace Rule30FrontierDebt

private theorem least (P : Nat → Prop) (n : Nat) (h : ∃k,k≤n ∧ P k) :
    ∃j,j≤n ∧ P j ∧ ∀i,i<j → ¬P i := by
  classical
  induction n with
  | zero =>
    obtain ⟨k,hk,hp⟩:=h
    have z:k=0:=by omega
    exact ⟨0,by decide,z ▸ hp,by intro i hi; omega⟩
  | succ n ih =>
    by_cases old : ∃k,k≤n ∧ P k
    · obtain ⟨j,hj,hp,allp⟩:=ih old
      exact ⟨j,by omega,hp,allp⟩
    · obtain ⟨j,hj,hp⟩:=h
      have z:j=n+1:=by
        apply Classical.byContradiction
        intro bad
        exact old ⟨j,by omega,hp⟩
      exact ⟨n+1,by omega,z ▸ hp,fun i hi v=>old ⟨i,by omega,v⟩⟩

/-- A previously established affine lower bound loses at most one more unit before
the next threshold. Its first failure must itself trigger a fresh exponential restart. -/
theorem extend (e : Nat → Nat) (inc : ∀r,e r<e (r+1))
    (restart : ∀r,e (r+1)=e r+1 → ∀u,u<2^r → e (r+1)+2*u≤e (r+1+u))
    (origin cutoff intercept losses : Nat) (gap : origin<cutoff)
    (prior : ∀s,origin≤s → s<cutoff → 2*s+intercept≤e s+losses)
    (s : Nat) (lo : origin≤s) (hi : s<cutoff+2^(cutoff-1)) :
    2*s+intercept≤e s+(losses+1) := by
  by_cases ok : 2*s+intercept≤e s+losses
  · omega
  let P (i : Nat) := origin≤i ∧ e i+losses<2*i+intercept
  obtain ⟨j,js,here,earlier⟩:=least P s ⟨s,Nat.le_refl _,lo,by omega⟩
  change origin≤j ∧ e j+losses<2*j+intercept at here
  have cut : cutoff≤j := by
    apply Classical.byContradiction
    intro bad
    have pr:=prior j here.1 (by omega)
    omega
  have back : j-1+1=j:=by omega
  have past : 2*(j-1)+intercept≤e (j-1)+losses := by
    have pr:=earlier (j-1) (by omega)
    change ¬(origin≤j-1 ∧ e (j-1)+losses<2*(j-1)+intercept) at pr
    omega
  have step:=inc (j-1)
  rw [back] at step
  have unit : e j=e (j-1)+1 := by omega
  have power : 2^(cutoff-1)≤2^(j-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have run:=restart (j-1) (by simpa only [back] using unit) (s-j) (by omega)
  rw [back,show j+(s-j)=s by omega] at run
  omega

def threshold : Nat → Nat
  | 0 => 265
  | n+1 => threshold n+2^(threshold n-1)

theorem threshold_grows (n : Nat) : 265+n≤threshold n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have p:=Nat.two_pow_pos (threshold n-1)
    rw [threshold]
    omega

/-- On the actual orbit, one unit of possible loss from slope two buys another
exponential increase in the range of dyadic time indices. -/
theorem all_scales (n s : Nat) (lo : 9≤s) (hi : s<threshold n) :
    2*s+7≤Rule30PinnedFrontier.actual s+n := by
  induction n generalizing s with
  | zero =>
    change s<265 at hi
    simpa using Rule30PinnedFrontier.through_264 s lo (by omega)
  | succ n ih =>
    apply extend Rule30PinnedFrontier.actual
      (Rule30UniformRays.increasing (Rule30LeftSeed.physical 1) Rule30PinnedFrontier.singleton
        (Rule30LeftSeed.physical_rule 1))
      (fun r unit u bound=>Rule30RaySpacing.after_unit (Rule30LeftSeed.physical 1)
        Rule30PinnedFrontier.singleton (Rule30LeftSeed.physical_rule 1) r unit u bound)
      9 (threshold n) 7 n (by have h:=threshold_grows n; omega) ih s lo hi

end Rule30FrontierDebt
#print axioms Rule30FrontierDebt.extend
#print axioms Rule30FrontierDebt.threshold_grows
#print axioms Rule30FrontierDebt.all_scales
