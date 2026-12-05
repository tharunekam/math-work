import BlackSlopeGeometry
import ClockSpacing

namespace Rule30BlackSlope
open Rule30BlackHealing Rule30AdaptiveRun Rule30LeftClocks Rule30PairSeparation Rule30SettledRun

theorem adaptive (x : Nat→Int→Bool) (seed : Rule30WhiteGap.single x) (law : RuleLaw x)
    (a K n : Nat)
    (age : 2*(8*clock (site x) (K+2)*(K+8*clock (site x) (K+2)+8))≤a)
    (run : ∀k<n,x (a+k) 0=true) : 5*n+3*K≤3*a+12 := by
  let v:=site x
  let P:=clock v (K+2)
  let h:=K+8*P+6
  have pos : 0<P := clock_pos _ _
  have outer : 2*(8*P*(h+2))≤a := age
  have cap : h+2≤a := age_covers pos (by omega)
  have base := site_base x seed law
  have chain := site_chain x law
  rcases two_crossings v (K+2) h (by dsimp [h]; omega) with small|large
  · let B:=h-2
    let p:=clock v h
    have ppos : 0<p := clock_pos _ _
    have tiny : p≤2*P := small
    have mul : h*p≤8*P*(h+2) := by
      rw [Nat.mul_comm h p]
      exact Nat.mul_le_mul (by omega) (by omega)
    have pref := prefix_bound v base chain h
    have time : h*p≤a-(a-B)/5 := by omega
    apply patch_retreat x seed law a K n B p ppos (by dsimp [B]; omega)
      (by dsimp [B,h]; omega) (by dsimp [B,h]; omega) _ run
    intro i hi q
    exact pair_clock x h (h*p) p (a-(a-B)/5) i pref time (by dsimp [B] at hi; omega) q
  · obtain ⟨i,j,ki,ij,jh,_,bad,lim⟩ := large
    let r:=j-2
    let A:=a-(a-(r+2))/5
    let p:=clock v (j+2)
    have ppos : 0<p := clock_pos _ _
    have tiny : p≤8*P := lim
    have mul : (j+2)*p≤8*P*(h+2) := by
      rw [Nat.mul_comm (j+2) p]
      exact Nat.mul_le_mul tiny (by omega)
    have time : (j+2)*p≤A := by dsimp [A]; omega
    have pref := prefix_bound v base chain (j+2)
    obtain ⟨T,off,on⟩ := jump_marks base chain j bad
    have mark : Mark x A r := actual_mark x A j (by omega)
      (constant_from_cycle ppos (pref j (by omega)) off A time)
      (constant_from_cycle ppos (pref (j+2) (by omega)) on A time)
    exact marker_retreat x law a K n r (by dsimp [r]; omega) (by dsimp [r]; omega) mark run

private theorem twice_index (s : Nat) (hs : 0<s) : 2*s≤2^s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases z : s=0
    · subst s; decide
    · have prev:=ih (by omega)
      rw [Nat.pow_succ]
      omega

/-- Logarithmic savings below the three-fifths black-run slope, for the true seed. -/
theorem logarithmic (x : Nat→Int→Bool) (seed : Rule30WhiteGap.single x) (law : RuleLaw x)
    (a s n : Nat) (hs : 0<s) (age : 2^(2*s+8)≤a)
    (run : ∀k<n,x (a+k) 0=true) : 5*n+15*s≤3*a+12 := by
  have edge (t : Nat) : site x 2 t=true := by
    unfold site
    rw [show ((2:Nat):Int)-2-(t:Int)= -(t:Int) by omega]
    exact (Rule30WhiteGap.edges x law seed t).1
  let M:=2^s
  let P:=clock (site x) (5*s+2)
  have cap : P≤M := five_power_bound (site_base x seed law) edge (site_chain x law) s
  have scale : 2*s≤M := twice_index s hs
  have p1 : 8*P≤8*M := by omega
  have p2 : 5*s+8*P+8≤15*M := by omega
  have eq : 2^(2*s+8)=256*(M*M) := by
    rw [show 2*s+8=8+(s+s) by omega,Nat.pow_add,Nat.pow_add]
  have product : 8*P*(5*s+8*P+8)≤128*(M*M) := calc
    8*P*(5*s+8*P+8) ≤ (8*M)*(15*M) := Nat.mul_le_mul p1 p2
    _ = (8*15)*(M*M) := by ac_rfl
    _ ≤ 128*(M*M) := Nat.mul_le_mul_right (M*M) (by decide)
  have outer : 2*(8*P*(5*s+8*P+8))≤a := by omega
  have bound := adaptive x seed law a (5*s) n outer run
  omega

theorem eventually_every_saving (x : Nat→Int→Bool) (seed : Rule30WhiteGap.single x)
    (law : RuleLaw x) (C : Nat) :
    ∃A, ∀a, A≤a → ∀n, (∀k<n,x (a+k) 0=true) → 5*n+C≤3*a := by
  refine ⟨2^(2*(C+2)+8),?_⟩
  intro a age n run
  have h:=logarithmic x seed law a (C+2) n (by omega) age run
  omega

end Rule30BlackSlope
#print axioms Rule30BlackSlope.adaptive
#print axioms Rule30BlackSlope.logarithmic
#print axioms Rule30BlackSlope.eventually_every_saving
