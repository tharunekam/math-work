import Mathlib

/-! Research-only finite modular certificates for band ten. They complement
the earlier reciprocal-band arithmetic core. No registered OMA target or
kernel acceptance is claimed by this source. -/
namespace MathFleet.W104.Band10

private theorem pow_period (b p o j : ℕ) (hp : 1 < p)
    (h : b^o % p = 1) : b^j % p = b^(j%o) % p := by
  have hpow (n : ℕ) : (b^o)^n % p = 1 := by
    induction n with
    | zero => simpa using (Nat.mod_eq_of_lt hp)
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih, h]
      simpa using (Nat.mod_eq_of_lt hp)
  calc
    b^j % p = b^(j%o + o*(j/o)) % p := by rw [Nat.mod_add_div]
    _ = (b^(j%o) * (b^o)^(j/o)) % p := by rw [pow_add, pow_mul]
    _ = b^(j%o) % p := by rw [Nat.mul_mod, hpow, Nat.mul_one, Nat.mod_mod]

private theorem affine_mod (D u a b p : ℕ) (h : a%p = b%p) :
    (D*a+u)%p = (D*b+u)%p := by
  have hh : D*a%p = D*b%p := by rw [Nat.mul_mod D a p, Nat.mul_mod D b p, h]
  calc
    (D*a+u)%p = ((D*a)%p+u%p)%p := Nat.add_mod _ _ _
    _ = ((D*b)%p+u%p)%p := by rw [hh]
    _ = (D*b+u)%p := (Nat.add_mod _ _ _).symm

private theorem no_affine_period (D p o j : ℕ) (hp : 1 < p) (ho : 0 < o)
    (h : 4^o % p = 1)
    (table : ∀ r : Fin o, (D*4^r.val+1)%p ≠ 0) :
    (D*4^j+1)%p ≠ 0 := by
  rw [affine_mod D 1 (4^j) (4^(j%o)) p (pow_period 4 p o j hp h)]
  exact table ⟨j%o, Nat.mod_lt _ ho⟩

-- For p dividing u exactly once, the second factor of a square must
-- be divisible by p. This suffices for each nonsquare listed below.
private theorem factor_condition (p u v D j x : ℕ) (hp : Nat.Prime p)
    (hu : u = p*v) (hv : ¬ p ∣ v)
    (h : x^2 = u*(D*4^j+1)) : p ∣ D*4^j+1 := by
  have hpx2 : p ∣ x*x := by
    rw [← pow_two, h, hu]
    exact ⟨v*(D*4^j+1), by ring⟩
  have hpx : p ∣ x := (hp.dvd_mul.mp hpx2).elim id id
  obtain ⟨w, hw⟩ := hpx
  rw [hw, hu] at h
  have hmul : p*(p*w*w) = p*(v*(D*4^j+1)) := by
    calc
      p*(p*w*w) = (p*w)^2 := by ring
      _ = p*v*(D*4^j+1) := h
      _ = p*(v*(D*4^j+1)) := by ring
  have hc : p*w*w = v*(D*4^j+1) := Nat.eq_of_mul_eq_mul_left hp.pos hmul
  have hd : p ∣ v*(D*4^j+1) := by
    rw [← hc]
    exact ⟨w*w, by ring⟩
  exact (hp.dvd_mul.mp hd).resolve_left hv

theorem no_u241 (x j : ℕ) : x^2 ≠ 241*(121*4^j+1) := by
  intro h
  have hd := factor_condition 241 241 1 121 j x (by decide) (by decide) (by decide) h
  exact (no_affine_period 121 241 12 j (by decide) (by decide) (by decide) (by decide))
    (Nat.dvd_iff_mod_eq_zero.mp hd)

theorem no_u249 (x j : ℕ) : x^2 ≠ 249*(193*4^j+1) := by
  intro h
  have hd := factor_condition 3 249 83 193 j x (by decide) (by decide) (by decide) h
  exact (no_affine_period 193 3 1 j (by decide) (by decide) (by decide) (by decide))
    (Nat.dvd_iff_mod_eq_zero.mp hd)

theorem no_u257 (x j : ℕ) : x^2 ≠ 257*(265*4^j+1) := by
  intro h
  have hd := factor_condition 257 257 1 265 j x (by decide) (by decide) (by decide) h
  exact (no_affine_period 265 257 8 j (by decide) (by decide) (by decide) (by decide))
    (Nat.dvd_iff_mod_eq_zero.mp hd)

theorem no_u265 (x j : ℕ) : x^2 ≠ 265*(337*4^j+1) := by
  intro h
  have hd := factor_condition 5 265 53 337 j x (by decide) (by decide) (by decide) h
  exact (no_affine_period 337 5 2 j (by decide) (by decide) (by decide) (by decide))
    (Nat.dvd_iff_mod_eq_zero.mp hd)

theorem no_u273 (x j : ℕ) : x^2 ≠ 273*(409*4^j+1) := by
  intro h
  have hd := factor_condition 3 273 91 409 j x (by decide) (by decide) (by decide) h
  exact (no_affine_period 409 3 1 j (by decide) (by decide) (by decide) (by decide))
    (Nat.dvd_iff_mod_eq_zero.mp hd)

theorem no_u281 (x j : ℕ) : x^2 ≠ 281*(481*4^j+1) := by
  intro h
  have hd := factor_condition 281 281 1 481 j x (by decide) (by decide) (by decide) h
  exact (no_affine_period 481 281 35 j (by decide) (by decide) (by decide) (by decide))
    (Nat.dvd_iff_mod_eq_zero.mp hd)

theorem no_u297 (x j : ℕ) : x^2 ≠ 297*(625*4^j+1) := by
  intro h
  have hd := factor_condition 11 297 27 625 j x (by decide) (by decide) (by decide) h
  exact (no_affine_period 625 11 5 j (by decide) (by decide) (by decide) (by decide))
    (Nat.dvd_iff_mod_eq_zero.mp hd)

theorem no_u305 (x j : ℕ) : x^2 ≠ 305*(697*4^j+1) := by
  intro h
  have hd := factor_condition 5 305 61 697 j x (by decide) (by decide) (by decide) h
  exact (no_affine_period 697 5 2 j (by decide) (by decide) (by decide) (by decide))
    (Nat.dvd_iff_mod_eq_zero.mp hd)

theorem no_u313 (x j : ℕ) : x^2 ≠ 313*(769*4^j+1) := by
  intro h
  have hd := factor_condition 313 313 1 769 j x (by decide) (by decide) (by decide) h
  exact (no_affine_period 769 313 78 j (by decide) (by decide) (by decide) (by decide))
    (Nat.dvd_iff_mod_eq_zero.mp hd)

theorem no_u321 (x j : ℕ) : x^2 ≠ 321*(841*4^j+1) := by
  intro h
  have hd := factor_condition 3 321 107 841 j x (by decide) (by decide) (by decide) h
  exact (no_affine_period 841 3 1 j (by decide) (by decide) (by decide) (by decide))
    (Nat.dvd_iff_mod_eq_zero.mp hd)

private theorem square_mod (x p : ℕ) : x^2%p = (x%p)^2%p := by
  rw [pow_two, pow_two, Nat.mul_mod x x p]

theorem no_u233 (x j : ℕ) : x^2 ≠ 233*(49*4^j+1) := by
  intro h
  have hd := factor_condition 233 233 1 49 j x (by decide) (by decide) (by decide) h
  have hr : (49*4^(j%29)+1)%233 = 0 := by
    rw [← affine_mod 49 1 (4^j) (4^(j%29)) 233
      (pow_period 4 233 29 j (by decide) (by decide))]
    exact Nat.dvd_iff_mod_eq_zero.mp hd
  have table : ∀ r : Fin 29, (49*4^r.val+1)%233=0 → r.val=9 := by decide
  have h9 : j%29=9 := table ⟨j%29, Nat.mod_lt _ (by decide)⟩ hr
  have hs : x^2 = 11417*4^j+233 := by rw [h]; ring
  have hx : x^2%59=30 := by
    rw [hs, affine_mod 11417 233 (4^j) (4^(j%29)) 59
      (pow_period 4 59 29 j (by decide) (by decide)), h9]
    decide
  have nonsquare : ∀ r : Fin 59, r.val^2%59 ≠ 30 := by decide
  exact nonsquare ⟨x%59, Nat.mod_lt _ (by decide)⟩ ((square_mod x 59).symm.trans hx)

theorem no_u329 (x j : ℕ) : x^2 ≠ 300377*4^j+329 := by
  intro h
  have hx : x^2%11=10 := by
    rw [h, Nat.add_mod, Nat.mul_mod]
    norm_num
  have nonsquare : ∀ r : Fin 11, r.val^2%11 ≠ 10 := by decide
  exact nonsquare ⟨x%11, Nat.mod_lt _ (by decide)⟩ ((square_mod x 11).symm.trans hx)

theorem no_u337 (x j : ℕ) : x^2 ≠ 331945*4^j+337 := by
  intro h
  have hx : x^2%3=2 := by
    rw [h, affine_mod 331945 337 (4^j) (4^(j%1)) 3
      (pow_period 4 3 1 j (by decide) (by decide))]
    simp
    <;> decide
  have nonsquare : ∀ r : Fin 3, r.val^2%3 ≠ 2 := by decide
  exact nonsquare ⟨x%3, Nat.mod_lt _ (by decide)⟩ ((square_mod x 3).symm.trans hx)

end MathFleet.W104.Band10
