import CertifiedLogRotation
import Init.Data.Nat.Lemmas

namespace Erdos1052.RotationSectorCut

open CertifiedLogRotation

abbrev S : Nat := 1000000000000000000000000000000
abbrev L : Nat := 357552004618083693165971307522
abbrev H : Nat := 321928094887362347870319429489
abbrev W : Nat := 86559105706133573143891833

/-- The original Euler interval, written without division or signed powers. -/
def EulerWindow (h B v r : Nat) : Prop :=
  ((2:Nat)^761-1)*2^r < 2^761*(h*2^B*41^v) ∧
  100000*(h*2^B*41^v) < 100006*2^r

/-- Weak bounds suffice here: both inequalities defining the Euler window are strict. -/
structure PowerCells : Prop where
  stepLo : 2^(5*S+L) ≤ (41:Nat)^S
  stepHi : (41:Nat)^S ≤ 2^(5*S+L+1)
  shiftLo : 2^(2*S+H) ≤ (5:Nat)^S
  shiftHi : (5:Nat)^S ≤ 2^(2*S+H+1)
  capHi : (100006:Nat)^S ≤ 2^(W+1)*100000^S
  reciprocalHi : ((2:Nat)^761)^S ≤ 2*(2^761-1)^S

private theorem exponentShift (d s e : Nat) :
    2^e * ((2:Nat)^d)^s = 2^(d*s+e) := by
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_comm]

/-- Adapter for strict positive-rational cells from the binary powering certificate. -/
theorem of_ratio_cells
    (h41 : 2^L * 32^S < (41:Nat)^S ∧ (41:Nat)^S < 2^(L+1)*32^S)
    (h5 : 2^H * 4^S < (5:Nat)^S ∧ (5:Nat)^S < 2^(H+1)*4^S)
    (hcap : (100006:Nat)^S < 2^(W+1)*100000^S)
    (hrec : ((2:Nat)^761)^S ≤ 2*(2^761-1)^S) : PowerCells := by
  have hi (d e : Nat) : 2^(e+1)*((2:Nat)^d)^S = 2^(d*S+e+1) := by
    rw [exponentShift, Nat.add_assoc]
  let ⟨a,b⟩ := h41
  let ⟨c,d⟩ := h5
  rw [show (32:Nat) = 2^5 from by decide, exponentShift] at a
  rw [show (32:Nat) = 2^5 from by decide, hi] at b
  rw [show (4:Nat) = 2^2 from by decide, exponentShift] at c
  rw [show (4:Nat) = 2^2 from by decide, hi] at d
  exact ⟨Nat.le_of_lt a, Nat.le_of_lt b, Nat.le_of_lt c, Nat.le_of_lt d,
    Nat.le_of_lt hcap, hrec⟩

private theorem raiseRatio {x y a b s T : Nat} (hs : s ≠ 0)
    (strict : a*x < b*y) (upper : b^s ≤ T*a^s) : x^s < T*y^s := by
  have h := Nat.pow_lt_pow_left strict hs
  rw [Nat.mul_pow, Nat.mul_pow] at h
  have k := Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right (y^s) upper)
  rw [Nat.mul_comm T (a^s), Nat.mul_assoc] at k
  exact Nat.lt_of_mul_lt_mul_left k

private theorem productBounds {v B s t z h lo hi : Nat}
    (hlo : 2^lo ≤ h^s) (hhi : h^s ≤ 2^hi)
    (zlo : 2^t ≤ z^s) (zhi : z^s ≤ 2^(t+1)) :
    2^(lo+B*s+t*v) ≤ (h*2^B*z^v)^s ∧
    (h*2^B*z^v)^s ≤ 2^(hi+B*s+(t+1)*v) := by
  have conv : (z^v)^s = (z^s)^v := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  rw [Nat.mul_pow, Nat.mul_pow, conv]
  constructor
  · simpa only [Nat.pow_add, Nat.pow_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul hlo (Nat.le_refl ((2^B)^s)))
        (Nat.pow_le_pow_left zlo v)
  · simpa only [Nat.pow_add, Nat.pow_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul hhi (Nat.le_refl ((2^B)^s)))
        (Nat.pow_le_pow_left zhi v)

/-- A genuine window forces an integer remainder in the finite lattice corridor. -/
theorem meetsCorridor {h B v r k off : Nat} (cells : PowerCells)
    (hlo : 2^(k*S+off) ≤ h^S) (hhi : h^S ≤ 2^(k*S+off+1))
    (interval : EulerWindow h B v r) : ¬ AvoidsCap (off:Int) (v:Int) := by
  obtain ⟨a,b⟩ := interval
  have lower := raiseRatio (s := S) (by decide) a cells.reciprocalHi
  have upper := raiseRatio (s := S) (by decide) b cells.capHi
  obtain ⟨prodLo,prodHi⟩ := productBounds (v:=v) (B:=B) hlo hhi cells.stepLo cells.stepHi
  have lo := Nat.lt_of_lt_of_le lower (Nat.mul_le_mul_left 2 prodHi)
  have hi := Nat.lt_of_le_of_lt prodLo upper
  rw [← Nat.pow_mul, Nat.mul_comm 2, ← Nat.pow_add_one] at lo
  rw [← Nat.pow_mul, ← Nat.pow_add] at hi
  have loExp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 lo
  have hiExp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hi
  intro avoid
  apply avoid ((r:Int)-(B:Int)-5*(v:Int)-(k:Int))
  dsimp only [scale, step, cap, S, L, W] at loExp hiExp ⊢
  omega

theorem unshifted_minimum {B v r : Nat} (cells : PowerCells) (vpos : 1 ≤ v)
    (interval : EulerWindow 1 B v r) : 1047649 ≤ v := by
  apply Nat.le_of_not_gt
  intro short
  have hit := meetsCorridor (k:=0) (off:=0) cells
    (by simp) (by simp) interval
  exact hit (unshifted_avoids (by omega) (by omega))

theorem shifted_minimum {B v r : Nat} (cells : PowerCells)
    (interval : EulerWindow 5 B v r) : 806816 ≤ v := by
  apply Nat.le_of_not_gt
  intro short
  have hit := meetsCorridor (k:=2) (off:=H) cells cells.shiftLo cells.shiftHi interval
  exact hit (shifted_avoids (by omega) (by omega))

set_option exponentiation.threshold 1024 in
/-- A strict hit in the interior of the encoded fractional cell yields a
genuine relaxed Euler window (with the chosen integral binary normalization). -/
theorem interiorWindow {h B v r k off : Nat} (cells : PowerCells)
    (hlo : 2^(k*S+off) ≤ h^S) (hhi : h^S ≤ 2^(k*S+off+1))
    (capLo : 2^W*100000^S < (100006:Nat)^S)
    (lo : r*S < (k*S+off)+B*S+(5*S+L)*v)
    (hi : (k*S+off+1)+B*S+(5*S+L+1)*v < W+r*S) :
    EulerWindow h B v r := by
  obtain ⟨prodLo,prodHi⟩ := productBounds (B:=B) (v:=v) hlo hhi cells.stepLo cells.stepHi
  let m := h*2^B*41^v
  let d := (2:Nat)^r
  have powLo := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_of_lt (by decide : 1<2) lo) prodLo
  have powHi := Nat.lt_of_le_of_lt prodHi (Nat.pow_lt_pow_of_lt (by decide : 1<2) hi)
  rw [Nat.pow_mul] at powLo
  rw [Nat.pow_add, Nat.pow_mul] at powHi
  have dm : d < m := (Nat.pow_lt_pow_iff_left (by decide : S ≠ 0)).1 powLo
  have scaled : (100000*m)^S < (100006*d)^S := by
    calc
      (100000*m)^S = 100000^S*m^S := Nat.mul_pow _ _ _
      _ < 100000^S*(2^W*d^S) := Nat.mul_lt_mul_of_pos_left powHi (Nat.pow_pos (by decide))
      _ = (2^W*100000^S)*d^S :=
        (Nat.mul_left_comm (100000^S) (2^W) (d^S)).trans (Nat.mul_assoc _ _ _).symm
      _ < 100006^S*d^S := Nat.mul_lt_mul_of_pos_right capLo (Nat.pow_pos (Nat.pow_pos (by decide)))
      _ = (100006*d)^S := (Nat.mul_pow _ _ _).symm
  constructor
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.sub_le ((2:Nat)^761) 1))
      (Nat.mul_lt_mul_of_pos_left dm (Nat.pow_pos (by decide)))
  · exact (Nat.pow_lt_pow_iff_left (by decide : S ≠ 0)).1 scaled

end Erdos1052.RotationSectorCut
