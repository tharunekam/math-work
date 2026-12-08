import RotationSectorBounds

/-! Common widened Euler interval for primitive sign factors, including a five
in the denominator. Floating-point logarithms are not required. -/
namespace Erdos1052.ReciprocalFiveRotation

open RotationSectorCut CertifiedLogRotation

def Window (h f B v r : Nat) : Prop :=
  (2^755-1)*(f*2^r) < 2^755*(h*2^B*41^v) ∧
    100000*(h*2^B*41^v) < 100006*(f*2^r)

private theorem negativeFiveAvoids {v : Int} (hv : 0 ≤ v) (ht : v < 2009) :
    AvoidsCap (-shift) v := by
  intro u ⟨lo, hi⟩
  let z := 1186*v-3317*u-1068
  have ident : 3317*(-shift+step*v-scale*u) =
      scale*z + 164509258619092114150452384987-681816389768473172949526*v := by
    dsimp only [z, shift, step, scale]
    omega
  have inv : v = 2794*(z+1068)-3317*(999*v-2794*u) := by dsimp [z]; omega
  have hz : z=0 := by dsimp only [cap, scale] at *; omega
  omega

private theorem denomBounds {f r k o : Nat}
    (lo : 2^(k*S+o) ≤ f^S) (hi : f^S ≤ 2^(k*S+o+1)) :
    2^(k*S+o+r*S) ≤ (f*2^r)^S ∧ (f*2^r)^S ≤ 2^(k*S+o+1+r*S) := by
  rw [Nat.mul_pow, Nat.pow_add 2 (k*S+o) (r*S), Nat.pow_add 2 (k*S+o+1) (r*S), Nat.pow_mul 2 r S]
  exact ⟨Nat.mul_le_mul_right _ lo, Nat.mul_le_mul_right _ hi⟩

private theorem weakenReciprocal (a b s : Nat)
    (h : a^s < 2^(0+1)*b^s) : a^s ≤ 2*b^s :=
  Nat.le_of_lt h

private theorem weakAt (a b s : Nat) (ea : a=2^755) (eb : b=2^755-1) (es : s=S)
    (h : a^s < 2^(0+1)*b^s) : ((2:Nat)^755)^S ≤ 2*(2^755-1)^S := by
  have out := weakenReciprocal a b s h
  subst a b s
  exact out

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
private theorem meets {h f B v r k t o p : Nat}
    (hl : 2^(k*S+o) ≤ h^S) (hu : h^S ≤ 2^(k*S+o+1))
    (fl : 2^(t*S+p) ≤ f^S) (fu : f^S ≤ 2^(t*S+p+1))
    (iw : Window h f B v r) : ¬ AvoidsCap ((o:Int)-p) v := by
  let cells := RotationSectorBounds.certifiedCells
  have reci : ((2:Nat)^755)^S ≤ 2*(2^755-1)^S :=
    @weakAt (2^755) (2^755-1) RotationPowerCells.scale rfl rfl rfl RotationPowerCells.reciprocal_cell_755.2
  have low := raiseRatio (s:=S) (by decide) iw.1 reci
  have high := raiseRatio (s:=S) (by decide) iw.2 cells.capHi
  obtain ⟨nl,nu⟩ := productBounds (v:=v) (B:=B) hl hu cells.stepLo cells.stepHi
  obtain ⟨dl,du⟩ := denomBounds (r:=r) fl fu
  have w := Nat.lt_of_le_of_lt dl (Nat.lt_of_lt_of_le low (Nat.mul_le_mul_left 2 nu))
  have x := Nat.lt_of_le_of_lt nl (Nat.lt_of_lt_of_le high (Nat.mul_le_mul_left _ du))
  rw [Nat.mul_comm 2, ← Nat.pow_add_one] at w
  rw [← Nat.pow_add] at x
  have a := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1 w
  have b := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1 x
  intro avoid
  apply avoid ((r:Int)+t-B-5*v-k)
  dsimp only [S,L,W,scale,step,cap] at a b ⊢
  omega

theorem unshifted {B v r : Nat} (pos : 1 ≤ v) (iw : Window 1 1 B v r) : 1047649 ≤ v := by
  apply Nat.le_of_not_gt
  intro lt
  have m := meets (k:=0) (t:=0) (o:=0) (p:=0) (by simp) (by simp) (by simp) (by simp) iw
  exact m (by simpa using unshifted_avoids (v:=(v:Int)) (by omega) (by omega))

theorem five {B v r : Nat} (iw : Window 5 1 B v r) : 806816 ≤ v := by
  apply Nat.le_of_not_gt
  intro lt
  let cells := RotationSectorBounds.certifiedCells
  have m := meets (k:=2) (t:=0) (o:=H) (p:=0) cells.shiftLo cells.shiftHi (by simp) (by simp) iw
  exact m (by simpa using shifted_avoids (v:=(v:Int)) (by omega) (by omega))

theorem inverseFive {B v r : Nat} (iw : Window 1 5 B v r) : 2009 ≤ v := by
  apply Nat.le_of_not_gt
  intro lt
  let cells := RotationSectorBounds.certifiedCells
  have m := meets (k:=0) (t:=2) (o:=0) (p:=H) (by simp) (by simp) cells.shiftLo cells.shiftHi iw
  apply m
  simpa using negativeFiveAvoids (v:=(v:Int)) (by omega) (by omega)

set_option exponentiation.threshold 12000 in
theorem inverseFive_first : Window 1 5 0 2009 10761 := by
  unfold Window
  decide +kernel

end Erdos1052.ReciprocalFiveRotation
