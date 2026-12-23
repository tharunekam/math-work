import Mathlib

/-! A square-factorization criterion for Sierpiński decompositions having z=p*x*y.
When p is 1 modulo 5, one divisor d of p²+5 with d equal to 4 modulo 5
forces its complementary divisor into the same residue class. -/

namespace SierpinskiQuadraticDivisor

def Solution (p : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    5*x*y*z = p*(y*z+x*z+x*y)

def UnitResidual (p : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 5*x*y = p*(x+y)+1

theorem solution_of_unit_residual {p : ℕ} (hp : 0 < p) (h : UnitResidual p) :
    Solution p := by
  obtain ⟨x,y,hx,hy,he⟩ := h
  refine ⟨x,y,p*x*y,hx,hy,Nat.mul_pos (Nat.mul_pos hp hx) hy,?_⟩
  calc
    5*x*y*(p*x*y) = (p*(x+y)+1)*(p*x*y) := by rw [he]
    _ = p*(y*(p*x*y)+x*(p*x*y)+x*y) := by ring

theorem factor_criterion {p : ℕ} (hclass : p%5=1) :
    UnitResidual p ↔ ∃ d : ℕ, d%5=4 ∧ d ∣ p^2+5 := by
  constructor
  · rintro ⟨x,y,hx,hy,he⟩
    have hX : p < 5*x := by
      apply Nat.lt_of_mul_lt_mul_right (show p*y < 5*x*y by
        rw [he, Nat.mul_add]
        omega)
    have hY : p < 5*y := by
      apply Nat.lt_of_mul_lt_mul_right (show p*x < 5*y*x by
        rw [show 5*y*x = 5*x*y by ring, he, Nat.mul_add]
        omega)
    let d := 5*x-p
    let e := 5*y-p
    have hd : d+p=5*x := by dsimp [d]; omega
    have hf : e+p=5*y := by dsimp [e]; omega
    refine ⟨d,by omega,e,?_⟩
    have H : (d+p)*(e+p) = (d+p+e+p)*p+5 := by
      calc
        (d+p)*(e+p) = 5*(5*x*y) := by rw [hd,hf]; ring
        _ = (d+p+e+p)*p+5 := by rw [he]; rw [show d+p+e+p=5*x+5*y by omega]; ring
    nlinarith only [H]
  · rintro ⟨d,hd,e,he⟩
    have left : (p^2+5)%5 = 1 :=
      ((show p ≡ 1 [MOD 5] from hclass).pow 2).add_right 5
    have hm : 1 = 4*(e%5)%5 := by
      calc
        1 = (p^2+5)%5 := left.symm
        _ = (d*e)%5 := congrArg (fun n : ℕ => n%5) he
        _ = 4*(e%5)%5 := by rw [Nat.mul_mod, hd]
    have he5 : e%5=4 := by omega
    let x := (p+d)/5
    let y := (p+e)/5
    have hX : 5*x = p+d := by dsimp [x]; omega
    have hY : 5*y = p+e := by dsimp [y]; omega
    refine ⟨x,y,by omega,by omega,?_⟩
    have H : (5*x)*(5*y) = (5*x+5*y)*p+5 := by
      rw [hX,hY]
      nlinarith only [he]
    nlinarith only [H]

theorem solve_of_divisor {p d : ℕ} (hp : p%5=1) (hd : d%5=4)
    (h : d ∣ p^2+5) : Solution p :=
  solution_of_unit_residual (by omega) ((factor_criterion hp).mpr ⟨d,hd,h⟩)

/-- Every listed root yields a whole infinite progression. -/
def roots : List (ℕ × ℕ) := [(149,12), (149,137), (229,37), (229,192), (269,110), (269,159), (349,56), (349,293), (389,165), (389,224), (409,182), (409,227), (449,176), (449,273), (509,153), (509,356)]

theorem roots_sound : ∀ row ∈ roots, row.1%5=4 ∧ (row.2^2+5)%row.1=0 := by
  intro row h
  have all : roots.all (fun e => decide (e.1%5=4 ∧ (e.2^2+5)%e.1=0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all row h)

theorem solve_root {p d r : ℕ} (hp : p%5=1) (hmem : (d,r) ∈ roots)
    (hmod : p ≡ r [MOD d]) : Solution p := by
  obtain ⟨hd,hr⟩ := roots_sound (d,r) hmem
  apply solve_of_divisor hp hd
  have h : p^2+5 ≡ r^2+5 [MOD d] := (hmod.pow 2).add_right 5
  apply Nat.dvd_of_mod_eq_zero
  change (p^2+5)%d = (r^2+5)%d at h
  exact h.trans hr

/-- More generally, the residual numerator can be t when x is a multiple of t.
Given a divisor d of p²+5t with 5t dividing p+d, the other divisor supplies y and
the third denominator is p*(x/t)*y. -/
theorem solve_scaled {p d t : ℕ} (hp : p%5=1) (_ht : 0<t)
    (hres : 5*t ∣ p+d) (hdiv : d ∣ p^2+5*t) : Solution p := by
  obtain ⟨b,hb⟩ := hres
  obtain ⟨e,he⟩ := hdiv
  let x := t*b
  have hx : 5*x = p+d := by
    dsimp [x]
    rw [hb]
    ring
  have hd5 : d%5=4 := by omega
  have left : (p^2+5*t)%5=1 := by
    rw [Nat.add_mul_mod_self_left]
    exact (show p ≡ 1 [MOD 5] from hp).pow 2
  have hm : 1=4*(e%5)%5 := by
    calc
      1 = (p^2+5*t)%5 := left.symm
      _ = (d*e)%5 := congrArg (fun n : ℕ => n%5) he
      _ = 4*(e%5)%5 := by rw [Nat.mul_mod,hd5]
  have he5 : e%5=4 := by omega
  let y := (p+e)/5
  have hy : 5*y = p+e := by dsimp [y]; omega
  have hxy : 5*x*y=p*(x+y)+t := by
    have H : (5*x)*(5*y)=(5*x+5*y)*p+5*t := by
      rw [hx,hy]
      nlinarith only [he]
    nlinarith only [H]
  have hyp : 0<y := by omega
  have hbp : 0<b := by
    by_contra! h
    rw [show b=0 by omega,Nat.mul_zero] at hb
    omega
  have hxp : 0<x := Nat.mul_pos _ht hbp
  let z := p*b*y
  have hz : 0<z := Nat.mul_pos (Nat.mul_pos (by omega) hbp) hyp
  refine ⟨x,y,z,hxp,hyp,hz,?_⟩
  calc
    5*x*y*z = (p*(x+y)+t)*z := by rw [hxy]
    _ = p*(y*z+x*z+x*y) := by dsimp [x,z]; ring

theorem solve_registered_progression {k q r t : ℕ} (ht : 0<t)
    (hbase : 5*t ∣ 278460) (hq : 5*t ∣ q+1)
    (hr : (r^2+5*t)%q=0) (hc : 278460*k+1 ≡ r [MOD q]) :
    Solution (278460*k+1) := by
  apply solve_scaled (d := q) (t := t) (by omega) ht
  · rw [show 278460*k+1+q=278460*k+(q+1) by omega]
    exact Nat.dvd_add (dvd_mul_of_dvd_left hbase k) hq
  · apply Nat.dvd_of_mod_eq_zero
    have hm : (278460*k+1)^2+5*t ≡ r^2+5*t [MOD q] := (hc.pow 2).add_right _
    change ((278460*k+1)^2+5*t)%q=(r^2+5*t)%q at hm
    exact hm.trans hr

end SierpinskiQuadraticDivisor
