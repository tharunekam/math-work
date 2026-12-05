import SettledRun

/-! Four-site backward healing of a checkerboard block, following Jean-Pierre
Goux and Claude's black-run proof, sponsor record R30-20261025-0554f7. -/
namespace Rule30BlackHealing
open Rule30PairSeparation

def checker (i : Int) : Bool := decide (i%2=0)

theorem shift1 (i : Int) : checker (i+1) = !(checker i) := by
  by_cases h : i%2=0
  · simp [checker,h,show (i+1)%2≠0 by omega]
  · simp [checker,h,show (i+1)%2=0 by omega]

theorem shift2 (i : Int) : checker (i+2)=checker i := by
  simp [checker,show (i+2)%2=i%2 by omega]

theorem shift3 (i : Int) : checker (i+3) = !(checker i) := by
  rw [show i+3=(i+1)+2 by omega,shift2,shift1]

theorem shift4 (i : Int) : checker (i+4)=checker i := by
  simp [checker,show (i+4)%2=i%2 by omega]

theorem checker_law : RuleLaw (fun _ i=>checker i) := by
  intro t i
  have left : checker (i-1) = !(checker i) := by
    rw [show i-1=(i+1)-2 by omega]
    have e:=shift2 ((i+1)-2)
    rw [show (i+1)-2+2=i+1 by omega,shift1] at e
    exact e.symm
  change checker i=(checker (i-1) ^^ (checker i || checker (i+1)))
  rw [left,shift1]
  cases checker i <;> rfl

private theorem heal4 : ∀v a b c d e f : Bool,
    (a ^^ (b || c))=(!v) → (b ^^ (c || d))=v →
    (c ^^ (d || e))=(!v) → (d ^^ (e || f))=v → a=v := by decide

/-- The black center at age A+s forces an earlier alternating block. -/
theorem backward_strip (x : Nat→Int→Bool) (law : RuleLaw x) (s A n : Nat)
    (run : ∀k<n, x (A+s+k) 0=true) (z : Int)
    (left : -((n: Int)+(s: Int))<z) (right : z≤ -4*(s: Int)) :
    x A z=checker z := by
  induction s generalizing A z with
  | zero =>
    let d:=(-z).toNat
    have nz : -(d:Int)=z := by dsimp [d]; omega
    have p := (Rule30BlackGap.forced x law A n (by simpa using run) d 0 (by dsimp [d]; omega)).1
    rw [Nat.add_zero,nz] at p
    have e : (d%2=0) ↔ z%2=0 := by dsimp [d]; omega
    simpa [checker,e] using p
  | succ s ih =>
    have old : ∀k<n, x ((A+1)+s+k) 0=true := by
      intro k hk
      rw [show (A+1)+s+k=A+(s+1)+k by omega]
      exact run k hk
    have past (w : Int) (lo : -((n:Int)+(s:Int))<w) (hi : w≤ -4*(s:Int)) : x (A+1) w=checker w := by
      apply ih <;> first | exact old | exact lo | exact hi
    have e1 := (law A (z+1)).symm.trans ((past (z+1) (by omega) (by omega)).trans (shift1 z))
    rw [show z+1-1=z by omega,show z+1+1=z+2 by omega] at e1
    have e2 := (law A (z+2)).symm.trans ((past (z+2) (by omega) (by omega)).trans (shift2 z))
    rw [show z+2-1=z+1 by omega,show z+2+1=z+3 by omega] at e2
    have e3 := (law A (z+3)).symm.trans ((past (z+3) (by omega) (by omega)).trans (shift3 z))
    rw [show z+3-1=z+2 by omega,show z+3+1=z+4 by omega] at e3
    have e4 := (law A (z+4)).symm.trans ((past (z+4) (by omega) (by omega)).trans (shift4 z))
    rw [show z+4-1=z+3 by omega,show z+4+1=z+5 by omega] at e4
    exact heal4 (checker z) (x A z) (x A (z+1)) (x A (z+2)) (x A (z+3))
      (x A (z+4)) (x A (z+5)) e1 e2 e3 e4

end Rule30BlackHealing
#print axioms Rule30BlackHealing.checker_law
#print axioms Rule30BlackHealing.backward_strip
