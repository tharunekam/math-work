prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Lemmas

namespace Erdos39.DensePrefixPowers

/-- With M=t⁴, X=t⁵, h=t³, and exactly s=t²−t retained old marks, the
division-free sliding-window obstruction bounds every interval by 11t² marks. -/
theorem bound {t K : Nat} (ht : 2≤t)
    (cert :
      let s := t^2-t
      let h := t^3
      let L := t^4+2*h-1
      L*K+(2*h)*(s*s) ≤ L*(2*s+2*h+t^5/(h+1))) :
    K≤11*t^2 := by
  let s := t^2-t
  let h := t^3
  let L := t^4+2*h-1
  let q := t^5/(h+1)
  change L*K+(2*h)*(s*s) ≤ L*(2*s+2*h+q) at cert
  have hp := Nat.pow_pos (n:=4) (show 0<t by omega)
  have hh := Nat.pow_pos (n:=3) (show 0<t by omega)
  change 0<h at hh
  have large : t^4≤L := by dsimp [L]; omega
  have ht' : t≤t^2 := by
    have h₁ := Nat.mul_le_mul_left t (show 1≤t by omega)
    simpa only [Nat.mul_one,Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using h₁
  have hs : s+t=t^2 := by dsimp [s]; omega
  have qs : q≤t^2 := by
    change t^5/(t^3+1)≤t^2
    apply (Nat.div_le_iff_le_mul (by omega)).mpr
    rw [show t^5=t^2*t^3 from Nat.pow_add t 2 3,Nat.mul_add,Nat.mul_one]
    omega
  have square : t^4≤s*s+2*h := by
    have e : t^4=(s+t)*(s+t) := by rw [hs]; exact Nat.pow_add t 2 2
    have f : h=(s+t)*t := by rw [hs]; exact Nat.pow_succ t 2
    rw [e,f]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm t s]
    omega
  have deficit : L≤s*s+4*h := by dsimp [L]; omega
  have geom : (2*h)*(4*h)≤L*(8*t^2) := by
    calc
      (2*h)*(4*h) = 8*(h*h) := Nat.mul_mul_mul_comm 2 h 4 h
      _ = 8*(t^4*t^2) := by
        change 8*(t^3*t^3)=8*(t^4*t^2)
        rw [←Nat.pow_add,←Nat.pow_add]
      _ ≤ 8*(L*t^2) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ large)
      _ = L*(8*t^2) := Nat.mul_left_comm _ _ _
  have charged := Nat.mul_le_mul_left (2*h) deficit
  rw [Nat.mul_add,Nat.mul_comm (2*h) L] at charged
  have row := Nat.mul_le_mul_left L (show 2*s+q≤3*t^2 by omega)
  have rhs : L*(2*s+2*h+q)=L*(2*s+q)+L*(2*h) := by
    rw [←Nat.mul_add L (2*s+q) (2*h)]
    exact congrArg (fun a => L*a) (show 2*s+2*h+q=2*s+q+2*h by omega)
  have total : L*(3*t^2)+L*(8*t^2)=L*(11*t^2) := by
    rw [←Nat.mul_add L (3*t^2) (8*t^2)]
    exact congrArg (fun a => L*a) (show 3*t^2+8*t^2=11*t^2 by omega)
  apply Nat.le_of_mul_le_mul_left (c:=L) (by omega) (by omega)

end Erdos39.DensePrefixPowers
