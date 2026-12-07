module
prelude
public import RoundedUnitGrid
public import RationalCubicShell

@[expose] public section
namespace Erdos41.RoundedUnitDilation
open RoundedUnitGrid RoundedUnitGridData

def grid : RationalCubicShell.Grid where
  J := J
  K := K
  W := W
  T := T
  rankCap := cap
  G := G
  selection := selection
  H := H
  top := top
  maxFourth := M
  Q := 6595474492870788538849520598387602084459093950464
  testCost := 444764588827213627608010318932904432907018675540323176498236501795073896212119438486097962729472
  lowSignal := 4869121516984789613947770735324926865697911982541532429800214713998508032
  K_down := K_down
  G_up := G_up
  maximum := maximum
  fits := fits
  selected := fun j hj k hk u e => RoundedUnitGridData.selected j k u hj hk e
  cube := fun _ => rfl
  quartic := RoundedUnitGrid.quartic_eq
  norm := RoundedUnitGrid.norm_eq
  lower := Int.le_of_eq RoundedUnitGrid.signal_eq.symm

theorem separates : grid.Separates 101 100 := by
  unfold RationalCubicShell.Grid.Separates
  decide +kernel

theorem endpoints : grid.K grid.J=2^69 ∧ grid.K 0=2^88 := RoundedUnitGrid.endpoints

theorem violation (t : Nat) (ht : 0<t) (image : Nat → Nat)
    (inj : ∀i j,100*t*2^69<i → i≤100*t*2^88 → 100*t*2^69<j → j≤100*t*2^88 →
      image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x =>
      ∃i,100*t*2^69<i ∧ i≤100*t*2^88 ∧ image i=x)) :
    ∃i,100*t*2^69<i ∧ i≤100*t*2^88 ∧ 101*i^3<100*image i := by
  have hp : 0<100*t := Nat.mul_pos (by decide) ht
  have bp : 0<1010000*t^3 := Nat.mul_pos (by decide) (Nat.pow_pos ht)
  have sc : 100*(1010000*t^3)=101*(100*t)^3 := by grind
  simpa only [endpoints.1,endpoints.2] using grid.violation 101 100 (100*t) (1010000*t^3) hp bp
    (by decide) (by decide) sc separates image
    (by simpa only [endpoints.1,endpoints.2] using inj)
    (by simpa only [endpoints.1,endpoints.2] using unique)

end Erdos41.RoundedUnitDilation
#print axioms Erdos41.RoundedUnitDilation.separates
#print axioms Erdos41.RoundedUnitDilation.violation
