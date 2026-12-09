import FixedPrimeRoot
import FixedPrimeSplit
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace BealCM

private theorem square_unit_six {u : ℕ} (hu : u.Coprime 6) : u ^ 2 ≡ 1 [MOD 6] := by
  have u2 : ¬ 2 ∣ u := Nat.prime_two.coprime_iff_not_dvd.mp
    (hu.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  have u3 : ¬ 3 ∣ u := Nat.prime_three.coprime_iff_not_dvd.mp
    (hu.coprime_dvd_right (by decide : 3 ∣ 6)).symm
  have h2 := (Nat.mod_modEq u 6).dvd_iff (by decide : 2 ∣ 6)
  have h3 := (Nat.mod_modEq u 6).dvd_iff (by decide : 3 ∣ 6)
  have ur : u % 6 = 1 ∨ u % 6 = 5 := by omega
  have rem : (u % 6) ^ 2 % 6 = u ^ 2 % 6 := (Nat.mod_modEq u 6).pow 2
  rcases ur with h | h <;> rw [h] at rem <;> exact rem.symm

private theorem sixteenth_power_class {p : ℕ} (hp : p.Prime) (hmin : 113 ≤ p) :
    (16 ^ (p ^ 3) : ℕ) ^ p ≡ 16 [MOD 25] := by
  have p5 : p.Coprime 5 := hp.coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 5) h
    omega
  have exponent : p ^ 4 ≡ 1 [MOD 5] := Nat.ModEq.pow_totient p5
  obtain ⟨k,hk⟩ := exponent.symm.dvd'
  have pp : 0 < p ^ 4 := pow_pos hp.pos 4
  have ex : p ^ 4 = 5 * k + 1 := by omega
  rw [← pow_mul, ← pow_succ, ex, pow_succ, pow_mul]
  simpa using (((by decide : (16 : ℕ) ^ 5 ≡ 1 [MOD 25]).pow k).mul_right 16)

private theorem odd_coprime_power {a k : ℕ} (h : a.Coprime 2) :
    a.Coprime (16 ^ k) := (h.pow_right 4).pow_right k

/-- Every fixed prime exponent in the registered Beal subproblem survives every
finite modulus, with exact positive coprime components and X coprime to 6. -/
theorem fixed_prime_models {p m : ℕ} (hp : p.Prime) (hmin : 113 ≤ p) (hm : 0 < m) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x.Coprime y ∧ x.Coprime z ∧ y.Coprime z ∧
      x ^ 5 + y ^ 3 ≡ z ^ p [MOD m] ∧
      5 ∣ x ∧ 3125 ∣ x ^ 5 ∧ ¬ 5 ∣ y ∧ ¬ 5 ∣ z ∧
      ¬ 3 ∣ y ∧ ¬ 3 ∣ z ∧ z % 2 = 1 ∧
      29 ∣ x * y ∧ (11 ∣ y ∨ 19 ∣ x) ∧
      (y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21) ∧ x.Coprime 6 := by
  obtain ⟨i,j,b,hmdiv,hbase,hbpos,h6b⟩ := split_modulus hm
  let a := 2 ^ (i+1) * 3 ^ (j+1)
  let u := 2755 * b
  let x := u ^ 2
  let v := 16 ^ (p ^ 3)
  let y := v ^ p
  let c := x ^ 5 + y ^ 3
  have h2b : Nat.Coprime 2 b := h6b.coprime_dvd_left (by decide : 2 ∣ 6)
  have h3b : Nat.Coprime 3 b := h6b.coprime_dvd_left (by decide : 3 ∣ 6)
  have hab : a.Coprime b := (h2b.pow_left _).mul_left (h3b.pow_left _)
  have hu : u.Coprime 6 := (by decide : Nat.Coprime 2755 6).mul_left h6b.symm
  have hx : x.Coprime 6 := hu.pow_left _
  have xm : x ≡ 1 [MOD 6] := square_unit_six hu
  have x2 : x.Coprime 2 := hx.coprime_dvd_right (by decide : 2 ∣ 6)
  have y3m : y ≡ 1 [MOD 3] := by
    simpa [y,v] using (((by decide : 16 ≡ 1 [MOD 3]).pow (p ^ 3)).pow p)
  have y2m : y ≡ 0 [MOD 2] := by
    have p3pos : p ^ 3 ≠ 0 := pow_ne_zero _ hp.ne_zero
    simpa only [y,v,zero_pow p3pos,zero_pow hp.ne_zero] using (((by decide : 16 ≡ 0 [MOD 2]).pow (p ^ 3)).pow p)
  have cm2 : c ≡ 1 [MOD 2] := by
    simpa [c] using (((xm.of_dvd (by decide : 2 ∣ 6)).pow 5).add (y2m.pow 3))
  have cm3 : c ≡ 2 [MOD 3] := by
    simpa [c] using (((xm.of_dvd (by decide : 3 ∣ 6)).pow 5).add (y3m.pow 3))
  have c2 : c.Coprime 2 := cm2.gcd_eq.trans (by decide)
  have c3 : c.Coprime 3 := cm3.gcd_eq.trans (by decide)
  have hca : c.Coprime a := (c2.pow_right _).mul_right (c3.pow_right _)
  have bu : b ∣ u := dvd_mul_left _ _
  have bx : b ∣ x := bu.trans (dvd_pow_self u (by decide : 2 ≠ 0))
  obtain ⟨z,hz,hzv,hza⟩ := glue_fifth_cube_root a b p x v (by dsimp [a]; positivity)
    hp.pos hab (smooth_totient_coprime hp hmin i j) bx hca
  have h2a : 2 ∣ a := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : i+1 ≠ 0)) _
  have h3a : 3 ∣ a := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega : j+1 ≠ 0)) _
  have z2 := hza.coprime_dvd_right h2a
  have z3 := hza.coprime_dvd_right h3a
  have nz2 := Nat.prime_two.coprime_iff_not_dvd.mp z2.symm
  have nz3 := Nat.prime_three.coprime_iff_not_dvd.mp z3.symm
  have vcb : v.Coprime b := ((h2b.pow_left 4).pow_left _)
  have zcb : z.Coprime b := hzv.gcd_eq.trans (vcb.pow_left 3)
  have zcx : z.Coprime x := ((zcb.coprime_dvd_right hbase).mul_right zcb).pow_right 2
  have baseq {q : ℕ} (hq : q ∣ 2755) : q ∣ x := (hq.trans hbase).trans bx
  have h5x := baseq (by decide : 5 ∣ 2755)
  have pr5 : Nat.Prime 5 := by decide
  have nz5 := pr5.coprime_iff_not_dvd.mp (zcb.coprime_dvd_right ((by decide : 5 ∣ 2755).trans hbase)).symm
  have y25 : y ≡ 16 [MOD 25] := sixteenth_power_class hp hmin
  have ny5 := fun hy => (by decide : ¬ 5 ∣ 16) ((y25.dvd_iff (by decide : 5 ∣ 25)).mp hy)
  have ny3 := fun hy => (by decide : ¬ 3 ∣ 1) ((y3m.dvd_iff (dvd_refl 3)).mp hy)
  have hy4 : y ^ 4 % 25 = 11 := y25.pow 4
  refine ⟨x,y,z,by dsimp [x,u]; positivity,by dsimp [y,v]; positivity,by omega,
    (odd_coprime_power x2).pow_right p,zcx.symm,((odd_coprime_power z2).pow_right p).symm,
    hz.symm.of_dvd hmdiv,h5x,pow_dvd_pow_of_dvd h5x 5,ny5,nz5,ny3,nz3,by omega,
    dvd_mul_of_dvd_left (baseq (by decide : 29 ∣ 2755)) y,Or.inr (baseq (by decide : 19 ∣ 2755)),
    Or.inl hy4,hx⟩

#print axioms fixed_prime_models
end BealCM
