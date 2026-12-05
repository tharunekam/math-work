module

prelude
public import ShortRmsCalibration
public import RoundedGridLedger

@[expose] public section
namespace Erdos41.ShortRmsCubicPrice
open ShortRmsCalibration
open GeometricBinLedger
open CubicGeometricCertificate (testNorm)

private theorem lower_rank (j : Nat) (hj : j<sourceGrid.J) :
    sourceGrid.K (j+1)≤sourceGrid.K j := sourceGrid.K_down j (j+1) (by omega) (by omega)

private theorem lower_physical (j : Nat) (hj : j<sourceGrid.J) :
    sourceGrid.T (j+1)≤sourceGrid.T j := T_down j (j+1) (by omega) (by omega)

private theorem d3 : 0<divisor^3 := Nat.pow_pos divisor_pos
private theorem Rp : 0<R := by decide

def grid : ChargedUpperShell.UpperGrid where
  J := sourceGrid.J
  K := K
  C := sourceGrid.C
  V := sourceGrid.V
  T := T
  G := sourceGrid.G
  selection := sourceGrid.selection
  H := H
  top := sourceGrid.top/divisor^3
  maxFourth := sourceGrid.maxFourth
  Q := Q
  testCost := testCost
  lowSignal := lowSignal
  K_down := fun j k jk kj => Nat.div_le_div_right (sourceGrid.K_down j k jk kj)
  G_up := sourceGrid.G_up
  maximum := sourceGrid.maximum
  budget := sourceGrid.budget
  fits := fun j hj k hk => IntegerBinRounding.add_cap _ _ _ _ d3 (sourceGrid.fits j hj k hk)
  selected := by
    intro j hj k hk u chosen
    obtain ⟨uj,cover⟩ := sourceGrid.selected j hj k hk u chosen
    exact ⟨uj,IntegerBinRounding.add_cap _ _ _ _ d3 cover⟩
  cubeCap := by
    intro j
    change (sourceGrid.K j/divisor)^3≤sourceGrid.T j/divisor^3
    rw [←sourceGrid.cube j]
    exact IntegerBinRounding.cube_cap _ _ divisor_pos
  charge := by
    have h := RoundedGridLedger.charge sourceGrid.J R divisor sourceGrid.K sourceGrid.C
      divisor_pos lower_rank rank_room
    rw [sourceGrid.charge] at h
    apply IntegerBinRounding.rounded_upper (R*divisor) ((R+1)*sourceGrid.Q) _
      (Nat.mul_pos Rp divisor_pos)
    simpa only [cast_mul] using h
  norm := by
    have h := RoundedGridLedger.norm sourceGrid.J R (divisor^3) sourceGrid.T sourceGrid.G
      d3 lower_physical physical_room
    have eq : testNorm (sourceGrid.T sourceGrid.J) sourceGrid.J sourceGrid.T sourceGrid.G=
        (sourceGrid.testCost:Int) := sourceGrid.norm
    rw [eq] at h
    apply IntegerBinRounding.rounded_upper (R*divisor^3) ((R+1)*sourceGrid.testCost) _
      (Nat.mul_pos Rp d3)
    simpa only [cast_mul] using h
  lower := by
    have h := RoundedGridLedger.signal sourceGrid.J R divisor sourceGrid.K sourceGrid.G
      sourceGrid.V sourceGrid.selection divisor_pos lower_rank rank_room
    have c := Int.mul_le_mul_of_nonneg_left sourceGrid.lower (Int.ofNat_zero_le ((R-1)^2))
    apply IntegerBinRounding.rounded_lower ((R*divisor)^2) ((R-1)^2*sourceGrid.lowSignal) _
      (Nat.pow_pos (Nat.mul_pos Rp divisor_pos))
    simpa only [cast_mul] using Int.le_trans c h

theorem separates : grid.Separates 3 2 := numerical

/-- Every integer dilation of the rounded shell forces a 3/2 price. -/
theorem violation (t : Nat) (positive : 0<t) (a : Nat → Nat)
    (inj : ∀i j,2*t*2^2250<i → i≤2*t*2^2990 → 2*t*2^2250<j →
      j≤2*t*2^2990 → a i=a j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,2*t*2^2250<i ∧ i≤2*t*2^2990 ∧ a i=x)) :
    ∃i,2*t*2^2250<i ∧ i≤2*t*2^2990 ∧ 3*i^3<2*a i := by
  have endLow : grid.K grid.J=2^2250 := endpoints.1
  have endHigh : 2*t*grid.K 0≤2*t*2^2990 := Nat.mul_le_mul_left _ endpoints.2
  have narrow (i : Nat) (il : 2*t*grid.K grid.J<i) (ih : i≤2*t*grid.K 0) :
      2*t*2^2250<i ∧ i≤2*t*2^2990 :=
    ⟨by simpa only [endLow] using il,Nat.le_trans ih endHigh⟩
  have site (x : Nat) (hx : ∃i,2*t*grid.K grid.J<i ∧ i≤2*t*grid.K 0 ∧ a i=x) :
      ∃i,2*t*2^2250<i ∧ i≤2*t*2^2990 ∧ a i=x := by
    obtain ⟨i,il,ih,e⟩ := hx
    exact ⟨i,(narrow i il ih).1,(narrow i il ih).2,e⟩
  have posA : 0<2*t := Nat.mul_pos (by decide) positive
  have posB : 0<12*t^3 := Nat.mul_pos (by decide) (Nat.pow_pos positive)
  obtain ⟨i,il,ih,price⟩ := grid.violation 3 2 (2*t) (12*t^3) posA posB (by decide) (by decide)
    (by grind) separates a
    (fun i j il ih jl jh => inj i j (narrow i il ih).1 (narrow i il ih).2
      (narrow j jl jh).1 (narrow j jl jh).2)
    (fun l r hl hr nl nr e => unique l r (fun x h => site x (hl x h))
      (fun x h => site x (hr x h)) nl nr e)
  exact ⟨i,(narrow i il ih).1,(narrow i il ih).2,price⟩

theorem explicit (a : Nat → Nat)
    (inj : ∀i j,2^2251<i → i≤2^2991 → 2^2251<j → j≤2^2991 → a i=a j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,2^2251<i ∧ i≤2^2991 ∧ a i=x)) :
    ∃i,2^2251<i ∧ i≤2^2991 ∧ 3*i^3<2*a i := by
  have lo : 2*1*2^2250=(2:Nat)^2251 := by decide +kernel
  have hi : 2*1*2^2990=(2:Nat)^2991 := by decide +kernel
  simpa only [lo,hi] using violation 1 (by decide) a
    (by simpa only [lo,hi] using inj) (by simpa only [lo,hi] using unique)

end Erdos41.ShortRmsCubicPrice
#print axioms Erdos41.ShortRmsCubicPrice.separates
#print axioms Erdos41.ShortRmsCubicPrice.violation
#print axioms Erdos41.ShortRmsCubicPrice.explicit
