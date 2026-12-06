import FourStrip

namespace Rule30FourFrequency

/-- Minimal nonnegative potential for the weighted four-site inequality. -/
def potential (b c d : Bool) : Nat :=
  if d then (if b then 0 else if c then 1 else 2)
  else (if b then (if c then 0 else 3) else (if c then 3 else 6))

theorem potential_le (b c d : Bool) : potential b c d ≤ 6 := by
  cases b <;> cases c <;> cases d <;> decide

theorem local_charge : ∀ a b c d r : Bool,
    potential b c d + 6 + FourStrip.white a ≤
      4*FourStrip.mass a b c d +
      potential (FourStrip.rule a b c) (FourStrip.rule b c d) (FourStrip.rule c d r) := by
  decide

def leftWhites (x : Nat → Int → Bool) (z : Int) : Nat → Nat
  | 0 => 0
  | n+1 => leftWhites x z n + FourStrip.white (x n z)

def pot (f : Int → Bool) (z : Int) := potential (f (z+1)) (f (z+2)) (f (z+3))

theorem step (x : Nat → Int → Bool)
    (update : ∀t j, x (t+1) j=FourStrip.rule (x t (j-1)) (x t j) (x t (j+1)))
    (t : Nat) (z : Int) :
    pot (x t) z + 6 + FourStrip.white (x t z) ≤
      4*FourStrip.stripe (x t) z+pot (x (t+1)) z := by
  unfold pot FourStrip.stripe
  simp only [update,show z+1-1=z by omega,show z+2-1=z+1 by omega,
    show z+3-1=z+2 by omega,show z+1+1=z+2 by omega,show z+2+1=z+3 by omega,
    show z+3+1=z+4 by omega]
  exact local_charge _ _ _ _ _

theorem weighted_four (x : Nat → Int → Bool)
    (update : ∀t j, x (t+1) j=FourStrip.rule (x t (j-1)) (x t j) (x t (j+1)))
    (n : Nat) (z : Int) :
    6*n + leftWhites x z n ≤ 4*FourStrip.whiteCount x z n+6 := by
  have aux (m : Nat) :
      pot (x 0) z + 6*m + leftWhites x z m ≤ 4*FourStrip.whiteCount x z m+pot (x m) z := by
    induction m with
    | zero => simp [leftWhites,FourStrip.whiteCount]
    | succ m ih =>
      have e:=step x update m z
      simp only [leftWhites,FourStrip.whiteCount]
      omega
  have e:=aux n
  have b : pot (x n) z≤6:=potential_le _ _ _
  omega

/-- The endpoint loss of six is already necessary at the first step. -/
theorem boundary_example : 6+FourStrip.white true=4*FourStrip.mass true true true true+6 := by decide

/-- The five ring phases of the familiar (11100) periodic orbit in space. -/
def tileBit (i : Nat) : Bool := decide (i%5<3)

theorem finite_tile : ∀ i : Fin 5, tileBit (i.val+2) =
    FourStrip.rule (tileBit (i.val+4)) (tileBit i.val) (tileBit (i.val+1)) := by decide

def tile (t : Nat) (z : Int) := tileBit (((z+2*(t:Int))%5).toNat)

theorem tile_rule (t : Nat) (z : Int) :
    tile (t+1) z=FourStrip.rule (tile t (z-1)) (tile t z) (tile t (z+1)) := by
  let u:=z+2*(t:Int)
  have h : (u%5).toNat<5 := by omega
  have finite:=finite_tile ⟨(u%5).toNat,h⟩
  unfold tile
  rw [show z+2*((t+1:Nat):Int)=u+2 by dsimp [u]; omega,
      show z-1+2*(t:Int)=u-1 by dsimp [u]; omega,
      show z+1+2*(t:Int)=u+1 by dsimp [u]; omega]
  change tileBit (((u+2)%5).toNat)=FourStrip.rule
    (tileBit (((u-1)%5).toNat)) (tileBit ((u%5).toNat)) (tileBit (((u+1)%5).toNat))
  change tileBit ((u%5).toNat+2) = FourStrip.rule (tileBit ((u%5).toNat+4))
    (tileBit (u%5).toNat) (tileBit ((u%5).toNat+1)) at finite
  have h2 : ((u+2)%5).toNat%5=((u%5).toNat+2)%5 := by omega
  have h4 : ((u-1)%5).toNat%5=((u%5).toNat+4)%5 := by omega
  have h1 : ((u+1)%5).toNat%5=((u%5).toNat+1)%5 := by omega
  unfold tileBit at finite ⊢
  rw [h2,h4,h1]
  exact finite

theorem tile_period (t : Nat) (z : Int) : tile (t+5) z=tile t z := by
  have e : (z+2*((t+5:Nat):Int))%5=(z+2*(t:Int))%5 := by omega
  exact congrArg (fun i : Int => tileBit i.toNat) e

private theorem tile_mult (m k : Nat) (z : Int) : tile (5*m+k) z=tile k z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 5*(m+1)+k=(5*m+k)+5 by omega,tile_period,ih]

private def fiveLeft (n : Nat) :=
  FourStrip.white (tile n 0)+FourStrip.white (tile (n+1) 0)+FourStrip.white (tile (n+2) 0)+
    FourStrip.white (tile (n+3) 0)+FourStrip.white (tile (n+4) 0)

private def fiveStrip (n : Nat) :=
  FourStrip.stripe (tile n) 0+FourStrip.stripe (tile (n+1)) 0+FourStrip.stripe (tile (n+2)) 0+
    FourStrip.stripe (tile (n+3)) 0+FourStrip.stripe (tile (n+4)) 0

theorem tile_counts (m : Nat) :
    leftWhites tile 0 (5*m)=2*m ∧ FourStrip.whiteCount tile 0 (5*m)=8*m := by
  have extendL (n : Nat) : leftWhites tile 0 (n+5)=leftWhites tile 0 n+fiveLeft n := by
    simp only [leftWhites,fiveLeft]
    omega
  have extendS (n : Nat) : FourStrip.whiteCount tile 0 (n+5)=FourStrip.whiteCount tile 0 n+fiveStrip n := by
    simp only [FourStrip.whiteCount,fiveStrip]
    omega
  induction m with
  | zero => decide
  | succ m ih =>
    have every (k : Nat) : tile (5*m+k)=tile k := funext (tile_mult m k)
    have first : tile (5*m)=tile 0 := by simpa using every 0
    have hL : fiveLeft (5*m)=2 := by
      unfold fiveLeft
      rw [first,every 1,every 2,every 3,every 4] <;> decide
    have hS : fiveStrip (5*m)=8 := by
      unfold fiveStrip
      rw [first,every 1,every 2,every 3,every 4] <;> decide
    rw [Nat.mul_succ,extendL,extendS,hL,hS]
    omega

theorem strip_of_left_balance (x : Nat → Int → Bool)
    (update : ∀t j, x (t+1) j=FourStrip.rule (x t (j-1)) (x t j) (x t (j+1)))
    (n E : Nat) (z : Int) (left : n≤2*leftWhites x z n+E) :
    13*n≤8*FourStrip.whiteCount x z n+12+E := by
  have h:=weighted_four x update n z
  omega

end Rule30FourFrequency
#print axioms Rule30FourFrequency.local_charge
#print axioms Rule30FourFrequency.weighted_four
#print axioms Rule30FourFrequency.boundary_example
#print axioms Rule30FourFrequency.tile_rule
#print axioms Rule30FourFrequency.tile_counts
#print axioms Rule30FourFrequency.strip_of_left_balance
