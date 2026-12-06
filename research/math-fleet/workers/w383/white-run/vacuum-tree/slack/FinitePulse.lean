import HalflineSupport
import ClockSpacing

namespace Rule30VacuumGap
open Rule30PairSeparation Rule30AdaptiveRun Rule30LeftClocks

/-- Even a right-infinite initial tail with a leftmost black cannot evolve
to a pulse supported entirely in the first K moving positions by this age. -/
theorem beyond_clock (x : Nat→Int→Bool) (seed : leftSeed x) (law : RuleLaw x) (a K : Nat)
    (age : 8*clock (site x) (K+2)*(K+8*clock (site x) (K+2)+8)≤a) :
    ∃j, K≤j ∧ x a ((j:Int)-(a:Int))=true := by
  let v:=site x
  let P:=clock v (K+2)
  let H:=K+8*P+6
  let f:=fun j : Nat=>x a ((j:Int)-(a:Int))
  have hp : 0<P := clock_pos _ _
  have old : 8*P*(H+2)≤a := age
  have bs:=base x seed law
  have chain:=site_chain x law
  apply Classical.byContradiction
  intro missing
  have blank (j : Nat) (large : K≤j) : f j=false := by
    cases bit : f j with
    | false => rfl
    | true => exact False.elim (missing ⟨j,large,bit⟩)
  rcases two_crossings v (K+2) H (by dsimp [H]; omega) with small|jumps
  · let p:=clock v H
    have pos : 0<p := clock_pos _ _
    have tiny : p≤2*P := small
    have time : H*p≤a := by
      rw [Nat.mul_comm H p]
      exact Nat.le_trans (Nat.mul_le_mul (by omega : p≤8*P) (by omega : H≤H+2)) old
    have edge : f 0=true := by simpa [f] using (left_edge x seed law a).1
    obtain ⟨b,bK,on,last⟩:=last_black f edge K
    have all (i : Nat) (bi : b<i) : f i=false := by
      by_cases below : i≤K
      · exact last i bi below
      · exact blank i (by omega)
    let r:=(b:Int)-(a:Int)
    have outside (z : Int) (rz : r<z) : x a z=false := by
      let i:=(z+(a:Int)).toNat
      have e : (i:Int)-(a:Int)=z := by dsimp [i,r] at *; omega
      have h:=all i (by dsimp [i,r] at *; omega)
      change x a ((i:Int)-(a:Int))=false at h
      rwa [e] at h
    have later := (moving_right x law a r on outside p).1
    have pref:=prefix_bound v bs chain H
    have loop:=pref (b+2*p+2) (by dsimp [H]; omega) a time
    change site x (b+2*p+2) (a+p)=site x (b+2*p+2) a at loop
    rw [offset,offset] at loop
    have phys : ((b+2*p:Nat):Int)-((a+p:Nat):Int)=r+(p:Int) := by dsimp [r]; omega
    rw [phys,later] at loop
    have absent:=all (b+2*p) (by omega)
    change x a (((b+2*p:Nat):Int)-(a:Int))=false at absent
    rw [absent] at loop
    cases loop
  · obtain ⟨i,j,ki,ij,jH,_,bad,tiny⟩:=jumps
    let p:=clock v (j+2)
    have pos : 0<p := clock_pos _ _
    have time : (j+2)*p≤a := by
      rw [Nat.mul_comm (j+2) p]
      exact Nat.le_trans (Nat.mul_le_mul tiny (by omega : j+2≤H+2)) old
    have pref:=prefix_bound v bs chain (j+2)
    obtain ⟨T,_,on⟩:=jump_marks bs chain j bad
    have mark := constant_from_cycle pos (pref (j+2) (by omega)) on a time
    change site x (j+2) a=true at mark
    rw [offset] at mark
    exact missing ⟨j,by omega,mark⟩

private theorem index_bound (s : Nat) (hs : 0<s) : 2*s≤2^s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases z : s=0
    · subst s; decide
    · have prev:=ih (by omega)
      rw [Nat.pow_succ]
      omega

theorem beyond_log (x : Nat→Int→Bool) (seed : leftSeed x) (law : RuleLaw x)
    (a s : Nat) (hs : 0<s) (age : 2^(2*s+7)≤a) :
    ∃j, 5*s≤j ∧ x a ((j:Int)-(a:Int))=true := by
  have edge (t : Nat) : site x 2 t=true := by
    have h:=offset x 0 t
    change site x 2 t=x t ((0:Int)-(t:Int)) at h
    simpa only [h,Int.zero_sub] using (left_edge x seed law t).1
  let M:=2^s
  let P:=clock (site x) (5*s+2)
  have cap : P≤M := five_power_bound (base x seed law) edge (site_chain x law) s
  have scale : 2*s≤M := index_bound s hs
  have p1 : 8*P≤8*M := by omega
  have p2 : 5*s+8*P+8≤15*M := by omega
  have eq : 2^(2*s+7)=128*(M*M) := by
    rw [show 2*s+7=7+(s+s) by omega,Nat.pow_add,Nat.pow_add]
  have product : 8*P*(5*s+8*P+8)≤128*(M*M) := calc
    8*P*(5*s+8*P+8) ≤ (8*M)*(15*M) := Nat.mul_le_mul p1 p2
    _ = (8*15)*(M*M) := by ac_rfl
    _ ≤ 128*(M*M) := Nat.mul_le_mul_right (M*M) (by decide)
  apply beyond_clock x seed law a (5*s)
  change 8*P*(5*s+8*P+8)≤a
  exact Nat.le_trans product (eq ▸ age)

end Rule30VacuumGap
#print axioms Rule30VacuumGap.beyond_clock
#print axioms Rule30VacuumGap.beyond_log
