module
prelude
public import RmsCubicPrice

@[expose] public section
namespace Erdos41.RmsImprovedPrice
open RmsGeometricScalar (A B J E D Z)

set_option maxRecDepth 32768
set_option maxHeartbeats 150000000

/-- A stricter comparison on the original finite integer grid. -/
theorem numerical : 1503*RmsGeometricScalar.high < 1000*RmsGeometricScalar.low := by
  decide +kernel

theorem separates : RmsCubicPrice.grid.Separates 1503 1000 := by
  unfold ChargedCubicShell.Grid.Separates
  exact GeometricSeparation.sufficient A B J E D Z 1503 1000
    (by decide) (by decide) (by decide) (by decide) (by decide) numerical

/-- A strictly separating integral grid yields cofinal cubic-price
violations for arbitrary injective integer enumerations of B3 rows. -/
theorem cofinal_of_grid (g : ChargedCubicShell.Grid) (p q : Nat)
    (hq : 0<q) (qp : q≤p) (bottom : 0<g.K g.J) (separation : g.Separates p q)
    (f : Nat → Nat) (inj : ∀i j,f i=f j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (n : Nat) :
    ∃j,n<j ∧ p*(j+1)^3<q*f j := by
  apply MovingShellTransfer.cofinal p q (fun t => q*t*g.K g.J) (fun t => q*t*g.K 0)
    _ _ f inj unique n
  · intro m
    have first : m+2≤q*(m+2) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (m+2) (Nat.succ_le_of_lt hq)
    have last : q*(m+2)≤q*(m+2)*g.K g.J := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (q*(m+2)) (Nat.succ_le_of_lt bottom)
    omega
  · intro t ht a localInj localUnique
    have hp : 0<p := Nat.lt_of_lt_of_le hq qp
    have scaled : q*(p*q^2*t^3)=p*(q*t)^3 := by
      simp only [Nat.mul_pow,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
      ac_rfl
    exact g.violation p q (q*t) (p*q^2*t^3) (Nat.mul_pos hq ht)
      (Nat.mul_pos (Nat.mul_pos hp (Nat.pow_pos hq)) (Nat.pow_pos ht)) hq qp
      scaled separation a localInj localUnique

theorem cofinal (f : Nat → Nat) (inj : ∀i j,f i=f j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (n : Nat) :
    ∃j,n<j ∧ 1503*(j+1)^3<1000*f j := by
  apply cofinal_of_grid RmsCubicPrice.grid 1503 1000 (by decide) (by decide)
    _ separates f inj unique n
  rw [RmsCubicPrice.endpoints.1]
  exact Nat.pow_pos (by decide)

end Erdos41.RmsImprovedPrice
#print axioms Erdos41.RmsImprovedPrice.numerical
#print axioms Erdos41.RmsImprovedPrice.separates
#print axioms Erdos41.RmsImprovedPrice.cofinal_of_grid
#print axioms Erdos41.RmsImprovedPrice.cofinal
