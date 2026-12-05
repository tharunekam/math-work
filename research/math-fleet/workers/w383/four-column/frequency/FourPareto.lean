import FourFrequency

namespace Rule30FourPareto
open Rule30FourFrequency (leftWhites tile)

/-- Three right-hand whites and the indicator that the last pair is white. -/
def potential (b c d : Bool) : Nat :=
  FourStrip.white b+FourStrip.white c+FourStrip.white d+FourStrip.white (c || d)

theorem bounded (b c d : Bool) : potential b c d≤4 := by
  cases b <;> cases c <;> cases d <;> decide

theorem local_charge : ∀ a b c d r : Bool,
    potential b c d+4+2*FourStrip.white a ≤ 3*FourStrip.mass a b c d+
      potential (FourStrip.rule a b c) (FourStrip.rule b c d) (FourStrip.rule c d r) := by decide

def pot (f : Int → Bool) (z : Int) := potential (f (z+1)) (f (z+2)) (f (z+3))

theorem step (x : Nat → Int → Bool)
    (update : ∀t j, x (t+1) j=FourStrip.rule (x t (j-1)) (x t j) (x t (j+1)))
    (t : Nat) (z : Int) :
    pot (x t) z+4+2*FourStrip.white (x t z) ≤ 3*FourStrip.stripe (x t) z+pot (x (t+1)) z := by
  unfold pot FourStrip.stripe
  simp only [update,show z+1-1=z by omega,show z+2-1=z+1 by omega,
    show z+3-1=z+2 by omega,show z+1+1=z+2 by omega,show z+2+1=z+3 by omega,
    show z+3+1=z+4 by omega]
  exact local_charge _ _ _ _ _

theorem weighted_four (x : Nat → Int → Bool)
    (update : ∀t j, x (t+1) j=FourStrip.rule (x t (j-1)) (x t j) (x t (j+1)))
    (n : Nat) (z : Int) : 4*n+2*leftWhites x z n ≤ 3*FourStrip.whiteCount x z n+4 := by
  have aux (m : Nat) : pot (x 0) z+4*m+2*leftWhites x z m ≤
      3*FourStrip.whiteCount x z m+pot (x m) z := by
    induction m with
    | zero => simp [leftWhites,FourStrip.whiteCount]
    | succ m ih =>
      have e:=step x update m z
      simp only [leftWhites,FourStrip.whiteCount]
      omega
  have a:=aux n
  have b : pot (x n) z≤4 := bounded _ _ _
  omega

theorem strip_of_left_balance (x : Nat → Int → Bool)
    (update : ∀t j, x (t+1) j=FourStrip.rule (x t (j-1)) (x t j) (x t (j+1)))
    (n E : Nat) (z : Int) (left : n≤2*leftWhites x z n+E) :
    5*n≤3*FourStrip.whiteCount x z n+4+E := by
  have h:=weighted_four x update n z
  omega

/-- White-centered fixed spatial checkerboard. -/
def checker (_ : Nat) (z : Int) := decide (z%2=1)

theorem checker_rule (t : Nat) (z : Int) :
    checker (t+1) z=FourStrip.rule (checker t (z-1)) (checker t z) (checker t (z+1)) := by
  have z01 : z%2=0 ∨ z%2=1 := by omega
  rcases z01 with zero | one
  · have l : (z-1)%2=1 := by omega
    have r : (z+1)%2=1 := by omega
    simp [checker,FourStrip.rule,zero,l,r]
  · have l : (z-1)%2=0 := by omega
    have r : (z+1)%2=0 := by omega
    simp [checker,FourStrip.rule,one,l,r]

theorem checker_counts (n : Nat) :
    leftWhites checker 0 n=n ∧ FourStrip.whiteCount checker 0 n=2*n := by
  have mask (t : Nat) : FourStrip.stripe (checker t) 0=2 := by rfl
  have left (t : Nat) : FourStrip.white (checker t 0)=1 := by rfl
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [leftWhites,FourStrip.whiteCount,mask,left]
    omega

/-- Finite proportions of true trajectories attaining the conditional line.
For a=5,b=1 their one-site average is exactly one half and their four-site
white fraction is exactly five twelfths at every complete set of periods. -/
theorem attainable_counts (a b m : Nat) :
    a*leftWhites tile 0 (5*m)+b*leftWhites checker 0 (5*m)=(2*a+5*b)*m ∧
    a*FourStrip.whiteCount tile 0 (5*m)+b*FourStrip.whiteCount checker 0 (5*m)=(8*a+10*b)*m := by
  obtain ⟨l,s⟩:=Rule30FourFrequency.tile_counts m
  obtain ⟨l',s'⟩:=checker_counts (5*m)
  have twoFive : 2*(5*m)=10*m := by omega
  rw [l,s,l',s',twoFive]
  constructor <;> simp only [Nat.add_mul] <;> ac_rfl

end Rule30FourPareto
#print axioms Rule30FourPareto.local_charge
#print axioms Rule30FourPareto.weighted_four
#print axioms Rule30FourPareto.strip_of_left_balance
#print axioms Rule30FourPareto.checker_rule
#print axioms Rule30FourPareto.checker_counts
#print axioms Rule30FourPareto.attainable_counts
