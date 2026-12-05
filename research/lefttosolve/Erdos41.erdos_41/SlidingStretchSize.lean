module
prelude
public import SmoothRectanglePacking
public import StretchFamilies

@[expose] public section
namespace Erdos41.SlidingStretchSize
open SmoothStretchPacking

def anchor (d P m : Nat) := m/(2048*d*P)
def extent (n : Nat) := n/32
def long (P m len : Nat) : Prop := m≤4*P*len
def cell (d P K m b len r : Nat) : Stretch :=
  ⟨b+extent len,anchor d P m,extent len,r,K*m^2⟩

theorem anchor_bounds {d P m : Nat} (dp : 0<d) (pp : 0<P) (large : 4096*d*P≤m) :
    0<anchor d P m ∧ (2048*d*P)*anchor d P m≤m ∧ m≤(4096*d*P)*anchor d P m := by
  let z := 2048*d*P
  let e := anchor d P m
  have zp : 0<z := Nat.mul_pos (Nat.mul_pos (by decide) dp) pp
  have ez : 4096*d*P=2*z := by dsimp [z]; grind only
  rw [ez] at large ⊢
  have qm := Nat.mod_add_div m z
  change m%z+z*e=m at qm
  have small := Nat.mod_lt m zp
  have pos : 0<e := by
    by_cases zero : e=0
    · rw [zero,Nat.mul_zero] at qm; omega
    · omega
  have ze := Nat.le_mul_of_pos_right z pos
  change 0<e ∧ z*e≤m ∧ 2*z*e≥m
  rw [Nat.mul_assoc 2 z e]; omega

theorem double_anchor (d P m : Nat) :
    2*anchor d P m≤anchor d P (2*m) := by
  exact Nat.mul_div_le_mul_div_assoc 2 m (2048*d*P)

theorem stretch_bounds {d P m len r : Nat} (dp : 0<d) (pp : 0<P) (large : 4096*d*P≤m)
    (offsets : 256*P*r≤m) (accept : long P m len) :
    let t := extent len
    let e := anchor d P m
    0<e ∧ r≤t ∧ 2*d*e≤t ∧ 17*t≤len ∧ len≤64*t := by
  let t := extent len
  let e := anchor d P m
  obtain ⟨ep,cap,_⟩ := anchor_bounds dp pp large
  have common := Nat.le_trans cap accept
  have align : 2048*d*P*e=P*(2048*d*e) := by ac_rfl
  have lr : 4*P*len=P*(4*len) := by ac_rfl
  change 2048*d*P*e≤4*P*len at common
  rw [align,lr] at common
  have clear := Nat.le_of_mul_le_mul_left common pp
  have aux := Nat.le_trans offsets accept
  have ar : 256*P*r=P*(256*r) := by ac_rfl
  change 256*P*r≤4*P*len at aux
  rw [ar,lr] at aux
  have ranged := Nat.le_of_mul_le_mul_left aux pp
  have div := Nat.mod_add_div len 32
  change len%32+32*t=len at div
  have rem := Nat.mod_lt len (by decide : 0<32)
  have scale : 2048*d*e=2048*(d*e) := Nat.mul_assoc _ _ _
  rw [scale] at clear
  have nonzero : 0<d*e := Nat.mul_pos dp ep
  change 0<e ∧ r≤t ∧ 2*d*e≤t ∧ 17*t≤len ∧ len≤64*t
  rw [Nat.mul_assoc 2 d e]
  omega

/-- Uniform anchor band shared by every smooth stretch in this scale.
It works even for a witnessing rank window beginning at zero. -/
theorem good (f : Nat → Nat) {d P K m b len r X : Nat} (dp : 0<d) (pp : 0<P)
    (cap : ∀i,f i≤(d*(i+1))^3) (large : 4096*d*P≤m) (offsets : 256*P*r≤m)
    (accept : long P m len) (volume : m*m*r=X)
    (smooth : ∀j,b≤j → j<b+len → f (j+1)≤f j+K*m^2) :
    Good f (K*X) (cell d P K m b len r) := by
  let e := anchor d P m
  let t := extent len
  obtain ⟨ep,rt,et,inside,_⟩ := stretch_bounds dp pp large offsets accept
  change 2*d*e≤t at et
  change 17*t≤len at inside
  have dbl : 2*e≤2*d*e := Nat.mul_le_mul_right _ (by omega)
  have order : 2*e≤b+t := by omega
  have mag : r*(K*m^2)=K*X := by rw [←volume]; grind only
  refine ⟨ep,order,rt,Nat.le_of_eq mag,?_,?_⟩
  · intro i _ top
    change i<2*e at top
    have bound := Nat.mul_le_mul_left d (show i+1≤2*e by omega)
    have commute : d*(2*e)=2*d*e := by ac_rfl
    rw [commute] at bound
    exact Nat.le_trans (cap i) (Nat.pow_le_pow_left (Nat.le_trans bound et) 3)
  · intro j lo hi
    change b+t≤j at lo; change j<b+t+16*t at hi
    exact smooth j (by omega) (by omega)

end Erdos41.SlidingStretchSize
#print axioms Erdos41.SlidingStretchSize.anchor_bounds
#print axioms Erdos41.SlidingStretchSize.stretch_bounds
#print axioms Erdos41.SlidingStretchSize.good
