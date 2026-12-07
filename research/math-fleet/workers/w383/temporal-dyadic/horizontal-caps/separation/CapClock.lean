prelude
import CapFront
import FinitePulse

namespace Rule30CapClock
open Rule30BlackWitness (Orbit Law)
open Rule30HorizontalCaps (Cap)
open Rule30PairSeparation Rule30AdaptiveRun Rule30LeftClocks Rule30VacuumGap

/-- All black on the bottom of a positive-height past cone gives white at its apex. -/
theorem solid_cone (x : Orbit) (law : Law x) (a p : Nat) (z : Int) (pos : 0<p)
    (solid : ∀w : Int,z-(p:Int)≤w → w≤z+(p:Int) → x a w=true) :
    x (a+p) z=false := by
  cases p with
  | zero => omega
  | succ p =>
    rw [show a+(p+1)=(a+1)+p by omega]
    cases b : x ((a+1)+p) z with
    | false => rfl
    | true =>
      obtain ⟨w,lo,hi,bit⟩:=Rule30BlackWitness.past x law (a+1) p z b
      rw [law,solid (w-1) (by omega) (by omega),solid w (by omega) (by omega)] at bit
      exact False.elim (Bool.noConfusion bit)

/-- A sufficiently settled moving prefix has a white bit in this bounded annulus. -/
theorem white_clock (x : Orbit) (seed : leftSeed x) (law : Law x) (a K : Nat)
    (age : 8*clock (site x) (K+2)*(K+8*clock (site x) (K+2)+8)≤a) :
    ∃j : Nat,K≤j ∧ j≤K+8*clock (site x) (K+2)+6 ∧ x a ((j:Int)-(a:Int))=false := by
  let v:=site x
  let P:=clock v (K+2)
  let H:=K+8*P+6
  have old : 8*P*(H+2)≤a := age
  have base' := Rule30VacuumGap.base x seed law
  have chain := site_chain x law
  apply Classical.byContradiction
  intro no
  have on (j : Nat) (lo : K≤j) (hi : j≤H) : x a ((j:Int)-(a:Int))=true := by
    cases b : x a ((j:Int)-(a:Int)) with
    | true => rfl
    | false => exact False.elim (no ⟨j,lo,hi,b⟩)
  rcases two_crossings v (K+2) H (by dsimp [H]; omega) with low|high
  · let p:=clock v H
    have ppos : 0<p:=clock_pos _ _
    have pl : p≤2*P:=low
    have time : H*p≤a:=by
      rw [Nat.mul_comm H p]
      exact Nat.le_trans (Nat.mul_le_mul (by omega : p≤8*P) (by omega : H≤H+2)) old
    let R:=K+2*p
    let z:=(R:Int)-((a+p:Nat):Int)
    have loc : R+2≤H:=by dsimp [R,H]; omega
    have later:=solid_cone x law a p z ppos (fun w lo hi=>by
      let j:=(w+(a:Int)).toNat
      have eq : (j:Int)=w+(a:Int):=by dsimp [j,z,R] at *; omega
      have one:=on j (by dsimp [z,R] at lo; omega) (by dsimp [z,R] at hi; omega)
      rwa [show (j:Int)-(a:Int)=w by omega] at one)
    have loop:=(prefix_bound v base' chain H) (R+2) loc a time
    change site x (R+2) (a+p)=site x (R+2) a at loop
    rw [offset,offset] at loop
    have here:=on R (by dsimp [R]; omega) (by omega)
    exact Bool.noConfusion (later.symm.trans (loop.trans here))
  · obtain ⟨i,j,ki,ij,jH,_,bad,near⟩:=high
    let p:=clock v (j+2)
    have pos : 0<p:=clock_pos _ _
    have time : (j+2)*p≤a:=by
      rw [Nat.mul_comm (j+2) p]
      exact Nat.le_trans (Nat.mul_le_mul near (by omega : j+2≤H+2)) old
    obtain ⟨T,off,_⟩:=jump_marks base' chain j bad
    have absent:=constant_from_cycle pos ((prefix_bound v base' chain (j+2)) j (by omega))
      off a time
    change x a ((j:Int)-2-(a:Int))=false at absent
    have eq : ((j-2:Nat):Int)=(j:Int)-2:=by omega
    have present:=on (j-2) (by omega) (by omega)
    rw [eq] at present
    exact Bool.noConfusion (absent.symm.trans present)

private theorem scale_index (s : Nat) (hs : 0<s) : 2*s≤2^s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases z:s=0
    · subst s; decide
    · have prev:=ih (by omega)
      rw [Nat.pow_succ]
      omega

theorem white_log (x : Orbit) (seed : leftSeed x) (law : Law x) (a s : Nat)
    (hs : 0<s) (age : 2^(2*s+7)≤a) :
    ∃j : Nat,5*s≤j ∧ j≤5*s+8*2^s+6 ∧ x a ((j:Int)-(a:Int))=false := by
  have edge (t:Nat) : site x 2 t=true:=by
    have h:=offset x 0 t
    change site x 2 t=x t ((0:Int)-(t:Int)) at h
    simpa only [h,Int.zero_sub] using (left_edge x seed law t).1
  let P:=clock (site x) (5*s+2)
  let M:=2^s
  have small : P≤M:=five_power_bound (Rule30VacuumGap.base x seed law) edge (site_chain x law) s
  have index : 2*s≤M:=scale_index s hs
  have product : 8*P*(5*s+8*P+8)≤2^(2*s+7):=calc
    8*P*(5*s+8*P+8) ≤ (8*M)*(15*M) :=
      Nat.mul_le_mul (by omega) (by omega)
    _ = (8*15)*(M*M) := by ac_rfl
    _ ≤ 128*(M*M) := Nat.mul_le_mul_right (M*M) (by decide)
    _ = 2^(2*s+7) := by
      rw [show 2*s+7=7+(s+s) by omega,Nat.pow_add,Nat.pow_add]
  obtain ⟨j,lo,hi,off⟩:=white_clock x seed law a (5*s) (Nat.le_trans product age)
  change j≤5*s+8*P+6 at hi
  exact ⟨j,lo,by change j≤5*s+8*M+6; omega,off⟩

/-- All-scale separation of two large centered caps, for every genuine orbit. -/
theorem separation (x : Orbit) (law : Law x) (a h e k s : Nat) (hs : 0<s) (he : 0<e)
    (first : Cap x a 0 h) (second : Cap x (a+(h+1)+e) 0 k)
    (height₁ : 2^(2*s+7)≤h+1) (height₂ : 2^(s+4)≤k+1) : 5*s+2≤2*e := by
  apply Classical.byContradiction
  intro no
  have scale:=scale_index s hs
  have big : 16*2^s≤k+1:=by
    have eq : 2^(s+4)=16*2^s:=by rw [Nat.pow_add,Nat.mul_comm]; rfl
    rwa [eq] at height₂
  have room : e+1≤k:=by omega
  obtain ⟨y,hy,on,off,q,qb,run⟩:=
    Rule30CapFront.right_half_witness x law a h e k first second room
  obtain ⟨j,jlo,jhi,absent⟩:=white_log y ⟨on,off⟩ hy (h+e) s hs (by omega)
  have enough : j-q<k-e:=by omega
  have present:=run (j-q) enough
  rw [show (q:Int)+((j-q:Nat):Int)=(j:Int) by omega] at present
  exact Bool.noConfusion (absent.symm.trans present)

end Rule30CapClock
#print axioms Rule30CapClock.solid_cone
#print axioms Rule30CapClock.white_clock
#print axioms Rule30CapClock.white_log
#print axioms Rule30CapClock.separation
