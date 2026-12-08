import ValuationWords

namespace E1052ValuationWords

private theorem orbit_mod (w b v : Nat) :
    orbit w (b % 2 ^ (w+2)) v = b ^ (2 ^ v) % 2 ^ (w+2) := by
  induction v generalizing b with
  | zero => simp [orbit]
  | succ v ih =>
    have sq : square w (b % 2 ^ (w+2)) = (b*b) % 2 ^ (w+2) := by
      exact (Nat.mul_mod b b (2^(w+2))).symm
    rw [orbit, sq, ih, ← Nat.pow_two b, ← Nat.pow_mul]
    have ex : 2 * 2 ^ v = 2 ^ (v+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [ex]

private theorem quarter_mod (a w : Nat) :
    ((a+3)/4) % 2^w = ((a % 2^(w+2)+3)/4) % 2^w := by
  let M := 2^w
  let t := a / (4*M)
  let r := a % (4*M)
  have eq : a = r + 4*(M*t) := by
    change a = a%(4*M)+4*(M*(a/(4*M)))
    rw [← Nat.mul_assoc]
    exact (Nat.mod_add_div a (4*M)).symm
  have h : (a+3)/4 = (r+3)/4 + M*t := by omega
  have period : 2^(w+2) = 4*M := by
    change 2^(w+2) = 4*2^w
    calc 2^(w+2) = 2^w * 2^2 := Nat.pow_add _ _ _
         _ = 4 * 2^w := Nat.mul_comm _ _
  rw [period]
  change ((a+3)/4) % M = ((r+3)/4) % M
  have div : M ∣ M*t := ⟨t, rfl⟩
  rw [h, Nat.add_mod, Nat.mod_eq_zero_of_dvd div, Nat.add_zero, Nat.mod_mod]

private theorem negate_mod {k r M : Nat} (hM : 0 < M) (hr : k % M = r % M) :
    (k + ((M-r%M)%M)) % M = 0 := by
  have h := Nat.mod_lt r hM
  have exactSum : k%M + (M-r%M) = M := by omega
  calc
    _ = (k%M + (M-r%M)%M)%M := by rw [Nat.add_mod, Nat.mod_mod]
    _ = (k%M + (M-r%M))%M := by
      simpa only [Nat.mod_mod] using (Nat.add_mod (k%M) (M-r%M) M).symm
    _ = 0 := by rw [exactSum, Nat.mod_self]


private theorem twoPowDvd {i j : Nat} (h : i ≤ j) : 2^i ∣ 2^j :=
  ⟨2^(j-i), by rw [← Nat.pow_add, show i+(j-i)=j by omega]⟩

private theorem add_mod_choice {u x y : Nat} (hx : x < u) (hy : y < u) :
    (x+y) % u = if x+y < u then x+y else x+y-u := by
  by_cases h : x+y < u
  · rw [if_pos h, Nat.mod_eq_of_lt h]
  · rw [if_neg h, Nat.mod_eq_sub_mod (by omega : u ≤ x+y),
      Nat.mod_eq_of_lt (by omega : x+y-u < u)]

private theorem cancel_add_mod {k d z u : Nat} (hu : 0 < u)
    (eq : (k+d)%u = (k+z)%u) : d%u = z%u := by
  have hk := Nat.mod_lt k hu
  have hd := Nat.mod_lt d hu
  have hz := Nat.mod_lt z hu
  rw [Nat.add_mod k d, Nat.add_mod k z, add_mod_choice hk hd, add_mod_choice hk hz] at eq
  split at eq <;> split at eq <;> omega

/-- The finite stock certificate implies a bound on every power of two
dividing the actual shifted successor, for arbitrary v and cofactor d. -/
theorem modulus_exponent_bound {w e B fuel b d j m v : Nat}
    (hb : b < 2^(w+2)) (check : scan w e B fuel b = true)
    (hd : d < 2^B) (len : d < 2^j)
    (hm : 2^m ∣ (b^(2^v)+3)/4 + d) : m < j+e := by
  let k := (b^(2^v)+3)/4
  let x := orbit w b v
  let z := complement w x
  have obs := all_orbit_words check v
  have hc : (cover z e &&& (2^(w-e+1)-1)) = 2^(w-e+1)-1 ∧ 2^B ≤ z := by
    simpa [wordOK, z, x] using obs
  have hx : x = b^(2^v) % 2^(w+2) := by
    simpa [x, Nat.mod_eq_of_lt hb] using orbit_mod w b v
  have hk : k%2^w = ((x+3)/4)%2^w := by
    rw [hx]
    exact quarter_mod _ _
  have sum : (k+z) % (2^w) = 0 := negate_mod (Nat.two_pow_pos w) hk
  have hz : z < 2^w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have sumDiv : 2^w ∣ k+z := by rwa [Nat.dvd_iff_mod_eq_zero]
  have agree (l : Nat) (hlw : l ≤ w) (hlm : l ≤ m) : d%2^l = z%2^l := by
    apply cancel_add_mod (k := k) (Nat.two_pow_pos l)
    have hkd : 2^l ∣ k+d := Nat.dvd_trans (twoPowDvd hlm) hm
    have hkz : 2^l ∣ k+z := Nat.dvd_trans (twoPowDvd hlw) sumDiv
    rw [Nat.mod_eq_zero_of_dvd hkd, Nat.mod_eq_zero_of_dvd hkz]
  have hmw : m < w := by
    by_cases h : w ≤ m
    · have eq := agree w (Nat.le_refl _) h
      rw [Nat.mod_eq_of_lt hz] at eq
      have bound := Nat.mod_le d (2^w)
      omega
    · omega
  by_cases ok : m < j+e
  · exact ok
  exfalso
  have hme : e ≤ m := by omega
  have hbit := low_word_bound hc.1 hme (Nat.le_of_lt hmw)
  rw [← agree m (Nat.le_of_lt hmw) (Nat.le_refl _)] at hbit
  have hpow : 2^j ≤ 2^(m-e) := Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.not_le_of_lt len) (Nat.le_trans hpow (Nat.le_trans hbit (Nat.mod_le _ _)))


theorem fermat_small_successor_bound {d j m v : Nat} (hd : d < 2^4000) (len : d < 2^j)
    (hm : 2^m ∣ (1238926361552897^(2^v)+3)/4 + d) : m < j+22 :=
  modulus_exponent_bound (b := 1238926361552897) (v := v)
    (by decide +kernel) fermat_small_certificate hd len hm

theorem fermat_large_successor_bound {d j m v : Nat} (hd : d < 2^4000) (len : d < 2^j)
    (hm : 2^m ∣ (93461639715357977769163558199606896584051237541638188580280321^(2^v)+3)/4 + d) : m < j+26 :=
  modulus_exponent_bound (b := 93461639715357977769163558199606896584051237541638188580280321) (v := v)
    (by decide +kernel) fermat_large_certificate hd len hm

theorem exceptional_successor_bound {d j m v : Nat} (hd : d < 2^4000) (len : d < 2^j)
    (hm : 2^m ∣ (10321^(2^v)+3)/4 + d) : m < j+23 :=
  modulus_exponent_bound (b := 10321) (v := v)
    (by decide +kernel) exceptional_certificate hd len hm

end E1052ValuationWords
