import Mathlib

namespace OMA.CoinCube489584

/-- Taking an integer upper root absorbs a fixed coefficient without real
powers. This is enough when the argument is taken along perfect powers. -/
theorem card_le_of_shifted_power_bound (m l C Y : ℕ) (hl : 0 < l)
    (h : (m+1-l)^l ≤ C * Y^l) : m ≤ l+C*Y := by
  have hcoeff := Nat.le_self_pow (by omega : l ≠ 0) C
  have hpow : (m+1-l)^l ≤ (C*Y)^l := by
    rw [mul_pow]
    exact h.trans (Nat.mul_le_mul_right _ hcoeff)
  have hroot := (Nat.pow_le_pow_iff_left (by omega : l ≠ 0)).mp hpow
  omega

/-- The abstract equal-block estimate becomes linear in a chosen upper l-th
root of the denomination cutoff. -/
theorem card_le_of_fiber_power (m k l X Y : ℕ) (hl : 0 < l) (hY : 0 < Y) (hX : X ≤ Y^l)
    (h : (m+1-l)^l ≤ l.factorial * ((l*X+1) * (l.factorial * (k-1)^l))) :
    m ≤ l + (l.factorial * ((l+1) * (l.factorial*(k-1)^l))) * Y := by
  apply card_le_of_shifted_power_bound _ _ _ _ hl
  have hp := Nat.pow_pos hY (n := l)
  have hx := Nat.mul_le_mul_left l hX
  have ha : l*X+1 ≤ (l+1)*Y^l := by rw [Nat.succ_mul]; omega
  calc
    _ ≤ l.factorial * ((l*X+1) * (l.factorial*(k-1)^l)) := h
    _ ≤ l.factorial * (((l+1)*Y^l) * (l.factorial*(k-1)^l)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)
    _ = _ := by ring

private theorem absorb_strict_power (z C a b : ℕ) (hc : C < z) (hab : a < b) :
    C*z^a < z^b := by
  have hz : 0 < z := by omega
  calc
    C*z^a < z*z^a := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hz)
    _ = z^(a+1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ z^b := Nat.pow_le_pow_right hz (by omega)

/-- A natural power scale that leaves a strictly positive exponent margin for
both uses of the finite shadow bound. Here `H=q+1`, `k=q+2`. -/
theorem integer_scale_exponent_gaps (q l : ℕ) :
    let H := q+1
    let e := H^2+H+1
    let D := H*e
    H*D < l →
      (H^2*l)*(q+2)+D < D*l ∧ (e*l*q)+D*H < (H^2*l)*H := by
  dsimp only
  intro hl
  let H := q+1
  let e := H^2+H+1
  let D := H*e
  change H*D < l at hl
  change (H^2*l)*(q+2)+D < D*l ∧ (e*l*q)+D*H < (H^2*l)*H
  have he1 : D*l = (H^2*l)*(q+2)+H*l := by dsimp [D,e,H]; ring
  have he2 : (H^2*l)*H = (e*l*q)+l := by dsimp [e,H]; ring
  have hdl : H*D = q*D+D := by dsimp [H]; ring
  have hhl : H*l = q*l+l := by dsimp [H]; ring
  have hc := Nat.mul_comm D H
  omega

/-- All constants and powers in this final comparison are natural numbers.
The premise `hshadow` is supplied by the actual protected-cube count. -/
theorem false_of_integer_cube_bounds
    (q z startExp linkExp binExp richExp I L N CI CL CR : ℕ)
    (hgap₁ : binExp*(q+2)+linkExp < richExp)
    (hgap₂ : startExp+linkExp*(q+1) < binExp*(q+1))
    (hscale : 2*(q+1) ≤ z^binExp)
    (hc₁ : CR*CL < z) (hc₂ : 2^(q+1)*(q+1).factorial*CI*CL^(q+1) < z)
    (hI : I ≤ CI*z^startExp) (hL : L ≤ CL*z^linkExp) (hN : z^richExp ≤ CR*(N*L))
    (hshadow : (z^binExp)^(q+2) ≤ N →
      (z^binExp+1-(q+1))^(q+1) ≤ (q+1).factorial * (I*L^(q+1))) : False := by
  have hm : (z^binExp)^(q+2) ≤ N := by
    by_contra hnot
    have hle : N ≤ (z^binExp)^(q+2) := by omega
    have hh : z^richExp < z^richExp := calc
      z^richExp ≤ CR*(N*L) := hN
      _ ≤ CR*((z^binExp)^(q+2)*(CL*z^linkExp)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hle hL)
      _ = (CR*CL) * z^(binExp*(q+2)+linkExp) := by
        rw [pow_add z (binExp*(q+2)) linkExp, pow_mul z binExp (q+2)]
        ring
      _ < z^richExp := absorb_strict_power _ _ _ _ hc₁ hgap₁
    exact (Nat.lt_irrefl _) hh
  have hB : z^binExp ≤ 2*(z^binExp+1-(q+1)) := by omega
  have hs := hshadow hm
  have hpow : (z^binExp)^(q+1) ≤ 2^(q+1)*(z^binExp+1-(q+1))^(q+1) := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hB _
  have hI' : I*L^(q+1) ≤ (CI*z^startExp)*(CL*z^linkExp)^(q+1) :=
    Nat.mul_le_mul hI (Nat.pow_le_pow_left hL _)
  have hh : z^(binExp*(q+1)) < z^(binExp*(q+1)) := calc
    z^(binExp*(q+1)) = (z^binExp)^(q+1) := pow_mul _ _ _
    _ ≤ 2^(q+1)*(z^binExp+1-(q+1))^(q+1) := hpow
    _ ≤ 2^(q+1)*((q+1).factorial*(I*L^(q+1))) := Nat.mul_le_mul_left _ hs
    _ ≤ 2^(q+1)*((q+1).factorial*((CI*z^startExp)*(CL*z^linkExp)^(q+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hI')
    _ = (2^(q+1)*(q+1).factorial*CI*CL^(q+1)) * z^(startExp+linkExp*(q+1)) := by
      rw [mul_pow CL (z^linkExp) (q+1), pow_add z startExp (linkExp*(q+1)), pow_mul z linkExp (q+1)]
      ring
    _ < z^(binExp*(q+1)) := absorb_strict_power _ _ _ _ hc₂ hgap₂
  exact (Nat.lt_irrefl _) hh

end OMA.CoinCube489584

#check OMA.CoinCube489584.card_le_of_shifted_power_bound
#print axioms OMA.CoinCube489584.card_le_of_shifted_power_bound
#check OMA.CoinCube489584.card_le_of_fiber_power
#print axioms OMA.CoinCube489584.card_le_of_fiber_power
#check OMA.CoinCube489584.integer_scale_exponent_gaps
#print axioms OMA.CoinCube489584.integer_scale_exponent_gaps
#check OMA.CoinCube489584.false_of_integer_cube_bounds
#print axioms OMA.CoinCube489584.false_of_integer_cube_bounds
