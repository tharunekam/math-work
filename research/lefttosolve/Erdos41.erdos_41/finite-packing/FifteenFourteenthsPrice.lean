module
prelude
public import GeometricPriceGrid
public import FiniteUnitCubicHorizon
public import CubicRunExtraction

@[expose] public section
namespace Erdos41.FifteenFourteenthsPrice
open UnitGeometricScalar (A B bins maxOffset power shift)

def grid := GeometricPriceGrid.make A B bins maxOffset power shift (by decide) (by decide)
  (fun d hd => (UnitGeometricScalar.safe_of_le d hd).1)
  (fun d hd => ⟨(UnitGeometricScalar.safe_of_le d hd).2.1,
                (UnitGeometricScalar.safe_of_le d hd).2.2.1⟩)

set_option exponentiation.threshold 1000000
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

theorem scalar : 15*UnitGeometricScalar.upper < 14*UnitGeometricScalar.lower := by decide +kernel

theorem separates : grid.Separates 15 14 := by
  unfold RationalCubicShell.Grid.Separates
  decide +kernel

theorem endpoints : grid.K grid.J=64^8192 ∧ grid.K 0=65^8192 := FiniteUnitCubicHorizon.endpoints

theorem cofinal (f : Nat → Nat) (inj : ∀i j,f i=f j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (n : Nat) :
    ∃i,n<i ∧ 15*(i+1)^3<14*f i :=
  grid.cofinal 15 14 (by decide) (by decide)
    (by rw [endpoints.1];exact Nat.pow_pos (by decide)) separates f inj unique n

private theorem widen (i j x y : Nat) (cap : 44*j≤45*i)
    (high : 15*i^3<14*x) (xy : x≤y) : j^3<y := by
  have span := Nat.pow_le_pow_left cap 3
  rw [Nat.mul_pow,Nat.mul_pow] at span
  have price : 14*(45:Nat)^3≤15*44^3 := by decide
  apply Nat.lt_of_mul_lt_mul_left (a:=14*44^3)
  calc (14*44^3)*j^3 = 14*(44^3*j^3) := by ac_rfl
       _ ≤ 14*(45^3*i^3) := Nat.mul_le_mul_left _ span
       _ = (14*45^3)*i^3 := by ac_rfl
       _ ≤ (15*44^3)*i^3 := Nat.mul_le_mul_right _ price
       _ = 44^3*(15*i^3) := by ac_rfl
       _ < 44^3*(14*x) := Nat.mul_lt_mul_of_pos_left high (by decide)
       _ = (14*44^3)*x := by ac_rfl
       _ ≤ (14*44^3)*y := Nat.mul_le_mul_left _ xy

/-- Every increasing B₃ sequence has arbitrarily late intervals containing
at least (i+1)/44 further ranks on which it exceeds the unit cubic. -/
theorem blocks (f : Nat → Nat) (mono : ∀i j,i≤j → f i≤f j) (inj : ∀i j,f i=f j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (n : Nat) :
    ∃i,n<i ∧ ∀j,i≤j → j≤i+(i+1)/44 → (j+1)^3<f j := by
  obtain ⟨i,hi,fast⟩ := cofinal f inj unique n
  refine ⟨i,hi,?_⟩
  intro j lo hi
  exact widen (i+1) (j+1) (f i) (f j) (by omega) fast (mono i j lo)

/-- The left endpoint of the contiguous run can be found inside each explicit rank shell. -/
theorem shell_blocks (t : Nat) (ht : 0<t) (f : Nat → Nat)
    (mono : ∀i j,i≤j → f i≤f j)
    (inj : ∀i j,14*t*64^8192<i → i≤14*t*65^8192 → 14*t*64^8192<j →
      j≤14*t*65^8192 → f i=f j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,14*t*64^8192<i ∧ i≤14*t*65^8192 ∧ f i=x)) :
    ∃i,14*t*64^8192<i ∧ i≤14*t*65^8192 ∧ ∀j,i≤j → j≤i+i/44 → j^3<f j := by
  have hp : 0<14*t := Nat.mul_pos (by decide) ht
  have bp : 0<2940*t^3 := Nat.mul_pos (by decide) (Nat.pow_pos ht)
  have scale : 14*(2940*t^3)=15*(14*t)^3 := by grind
  have w := grid.violation 15 14 (14*t) (2940*t^3) hp bp (by decide) (by decide) scale separates f
    (by simpa only [endpoints.1,endpoints.2] using inj)
    (by simpa only [endpoints.1,endpoints.2] using unique)
  rw [endpoints.1,endpoints.2] at w
  obtain ⟨i,lo,hi,fast⟩ := w
  refine ⟨i,lo,hi,?_⟩
  intro j ij bound
  exact widen i j (f i) (f j) (by omega) fast (mono i j ij)

/-- Every sufficiently long prefix contains a contiguous interval with more than
N/2^189 terms exceeding their rank cubes. -/
theorem every_prefix (f : Nat → Nat) (mono : ∀i j,i≤j → f i≤f j)
    (inj : ∀i j,f i=f j → i=j) (unique : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (N : Nat) (long : 225*65^8192≤N) :
    ∃i,i+N/(2^189)≤N ∧ ∀j,i≤j → j≤i+N/(2^189) → j^3<f j := by
  apply CubicRunExtraction.prefix_block (64^8192) (65^8192) (2^189) (Nat.pow_pos (by decide))
    (Nat.pow_pos (by decide)) CubicRunExtraction.ratio (fun j => j^3<f j) _ N long
  intro t ht
  apply shell_blocks t ht f mono
  · intro i j _ _ _ _ he
    exact inj i j he
  · intro left right hl hr nl nr eq
    apply unique left right _ _ nl nr eq
    · intro x hx
      obtain ⟨i,_,_,hi⟩ := hl x hx
      exact ⟨i,hi⟩
    · intro x hx
      obtain ⟨i,_,_,hi⟩ := hr x hx
      exact ⟨i,hi⟩

end Erdos41.FifteenFourteenthsPrice
#print axioms Erdos41.FifteenFourteenthsPrice.scalar
#print axioms Erdos41.FifteenFourteenthsPrice.separates
#print axioms Erdos41.FifteenFourteenthsPrice.cofinal
#print axioms Erdos41.FifteenFourteenthsPrice.blocks
#print axioms Erdos41.FifteenFourteenthsPrice.shell_blocks
#print axioms Erdos41.FifteenFourteenthsPrice.every_prefix
