import OMAStatements.S_oeis_a235334

namespace A235334Review

/-- Two positive complementary pairs determine the quartic parameter. -/
theorem normalize (n : ℕ) (hn : 3 < n)
    (hall : ∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) :
    ∃ u : ℕ, 2 ≤ u ∧ n + 1 = 4 * u ^ 4 ∧ n = (2 * u ^ 2 - 1) * (2 * u ^ 2 + 1) := by
  obtain ⟨s, hs⟩ := hall 1 n (by norm_num) (by omega) (one_mul n)
  have hs3 : 3 ≤ s := by nlinarith
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hnt : n = t * (t + 2) := by nlinarith
  obtain ⟨r, hr⟩ := hall t (t + 2) (by omega) (by omega) hnt.symm
  have hre : Even (r * r) := ⟨t + 1, by omega⟩
  obtain ⟨u, rfl⟩ : Even r := (Nat.even_mul.mp hre).elim id id
  have hu : t + 1 = 2 * u ^ 2 := by nlinarith
  have hu2 : 2 ≤ u := by
    by_contra! h
    have hz : u = 0 ∨ u = 1 := by omega
    rcases hz with h0 | h1 <;> subst u <;> norm_num at hu <;> omega
  refine ⟨u, hu2, ?_, ?_⟩
  · calc
      n + 1 = 1 + n := Nat.add_comm _ _
      _ = (t + 1) * (t + 1) := hs
      _ = 4 * u ^ 4 := by rw [hu]; ring
  · symm
    rw [hnt]
    congr 1 <;> omega

end A235334Review

#check (_root_.A235334Review.normalize :
  ∀ n : ℕ, 3 < n →
    (∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) →
    ∃ u : ℕ, 2 ≤ u ∧ n + 1 = 4 * u ^ 4 ∧ n = (2 * u ^ 2 - 1) * (2 * u ^ 2 + 1))
#print axioms A235334Review.normalize

namespace A235334Review

/-- Cancelling a prime from a square of the form p(x+y) leaves another factor p. -/
private theorem scaledSquareSum {p x y : ℕ} (hp : p.Prime) (h : IsSquare (p * x + p * y)) :
    p ∣ x + y := by
  obtain ⟨r, hr⟩ := h
  have hrr : p ∣ r * r := ⟨x + y, by rw [← hr]; ring⟩
  obtain ⟨s, hs⟩ := (hp.dvd_mul.mp hrr).elim id id
  refine ⟨s * s, ?_⟩
  apply Nat.mul_left_cancel hp.pos
  calc
    p * (x + y) = r * r := by rw [← hr]; ring
    _ = p * (p * (s * s)) := by rw [hs]; ring

/-- The pairs (3,3m) and (9,m) exclude every positive multiple of nine. -/
private theorem nineImpossible {n : ℕ} (hn : 0 < n)
    (hall : ∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b))
    (h9 : 3 * 3 ∣ n) : False := by
  obtain ⟨m, hm⟩ := h9
  have hmpos : 0 < m := by omega
  have hdiv : 3 ∣ 1 + m := scaledSquareSum (by decide : Nat.Prime 3)
    (hall (3 * 1) (3 * m) (by decide) (by positivity) (by rw [hm]; ring))
  obtain ⟨r, hr⟩ := hall (3 * 3) m (by decide) hmpos hm.symm
  obtain ⟨q, hq⟩ := hdiv
  have hres : (r * r) % 3 = 2 := by omega
  have hmod : ((r % 3) * (r % 3)) % 3 = 2 := (Nat.mul_mod r r 3).symm.trans hres
  have hcases : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hcases with h | h | h <;> rw [h] at hmod <;> norm_num at hmod

/-- If one normalized factor contains a prime square, the other is ±2 modulo p.
The two pairs containing p show its square is 1 modulo p, forcing p to divide 3. -/
private theorem squareSidePrime {n p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hab : a * b = n) (hd : b = a + 2 ∨ a = b + 2) (hppa : p * p ∣ a)
    (hall : ∀ i j : ℕ, 0 < i → 0 < j → i * j = n → IsSquare (i + j)) : p ∣ 3 := by
  obtain ⟨k, hk⟩ := hppa
  have hppos := hp.pos
  have hkp : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz, Nat.mul_zero] at hk
    omega
  have h1 : p ∣ 1 + k * b := scaledSquareSum hp
    (hall (p * 1) (p * (k * b)) (by positivity) (by positivity) (by rw [← hab, hk]; ring))
  have h2 : p ∣ b + k := scaledSquareSum hp
    (hall (p * b) (p * k) (by positivity) (by positivity) (by rw [← hab, hk]; ring))
  have he1 : 1 + (k : ZMod p) * (b : ZMod p) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (1 + k * b) p).2 h1
  have he2 : (b : ZMod p) + (k : ZMod p) = 0 := by
    simpa only [Nat.cast_add] using (ZMod.natCast_eq_zero_iff (b + k) p).2 h2
  have hb2 : (b : ZMod p) ^ 2 = 1 := by
    linear_combination (b : ZMod p) * he2 - he1
  have hpa : p ∣ a := ⟨p * k, by rw [hk]; ring⟩
  have ha0 := (ZMod.natCast_eq_zero_iff a p).2 hpa
  have hbpm : (b : ZMod p) = 2 ∨ (b : ZMod p) = -2 := by
    rcases hd with hd | hd
    · left
      rw [hd, Nat.cast_add, ha0]
      norm_num
    · right
      have he := congrArg (fun v : ℕ => (v : ZMod p)) hd
      change (a : ZMod p) = ((b + 2 : ℕ) : ZMod p) at he
      rw [Nat.cast_add, ha0] at he
      linear_combination -he
  have hzero : (3 : ZMod p) = 0 := by
    rcases hbpm with h | h <;> rw [h] at hb2 <;> linear_combination hb2
  exact (ZMod.natCast_eq_zero_iff 3 p).mp hzero

/-- Every positive integer whose positive complementary factor pairs have square sums
is squarefree. -/
theorem squarefree (n : ℕ) (hn : 0 < n)
    (hall : ∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) : Squarefree n := by
  by_cases hsmall : n ≤ 3
  · have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with h | h | h <;> subst n
    · exact squarefree_one
    · exact Nat.prime_two.prime.squarefree
    · exact Nat.prime_three.prime.squarefree
  obtain ⟨u, hu, hquart, hfac⟩ := normalize n (by omega) hall
  let a := 2 * u ^ 2 - 1
  let b := 2 * u ^ 2 + 1
  have hupos : 0 < u := by omega
  have hus : 0 < u ^ 2 := by positivity
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hdiff : b = a + 2 := by dsimp [a, b]; omega
  have hab : a * b = n := hfac.symm
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hpp
  have hone : p ∣ n := (show p ∣ p * p from ⟨p, rfl⟩).trans hpp
  have hne2 : p ≠ 2 := by
    intro heq
    subst p
    omega
  have hp2 : ¬p ∣ 2 := by
    intro h
    have hlo := hp.two_le
    have hhi := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have hppab : p ^ 2 ∣ a * b := by simpa only [sq, hab] using hpp
  have hp3 : p ∣ 3 := by
    by_cases hpa : p ∣ a
    · have hpb : ¬p ∣ b := by
        intro hpb
        have hsub := Nat.dvd_sub hpb hpa
        have htwo : b - a = 2 := by omega
        rw [htwo] at hsub
        exact hp2 hsub
      have hd : p * p ∣ a := by
        simpa only [sq] using hp.prime.pow_dvd_of_dvd_mul_right 2 hpb hppab
      exact squareSidePrime hp ha hb hab (Or.inl hdiff) hd hall
    · have hd : p * p ∣ b := by
        simpa only [sq] using hp.prime.pow_dvd_of_dvd_mul_left 2 hpa hppab
      have hba : b * a = n := (Nat.mul_comm b a).trans hab
      exact squareSidePrime hp hb ha hba (Or.inr hdiff) hd hall
  have heq : p = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3).resolve_left hp.ne_one
  subst p
  exact nineImpossible hn hall hpp

end A235334Review

#check (_root_.A235334Review.squarefree :
  ∀ n : ℕ, 0 < n →
    (∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) → Squarefree n)
#print axioms A235334Review.squarefree

namespace A235334Descent

private theorem no_small_multiple (m a : ℤ) (hm : 0 < m) (ha : 0 < a) (hlt : a < m) : ¬ m ∣ a := by
  rintro ⟨t, ht⟩
  have htp : 0 < t := by
    by_contra! hn
    have hz := mul_nonpos_of_nonneg_of_nonpos hm.le hn
    linarith
  have ht1 : 0 ≤ t - 1 := by omega
  have hz := mul_nonneg hm.le ht1
  nlinarith only [hz, ht, hlt]

private theorem algebra_int (D k u A B C x y X Y : ℤ)
    (hD : 0 < D) (hk : 0 < k) (hku : k ≤ D) (hu : u = D*k)
    (hA : A+1 = 2*u^2) (hprime : Prime A) (hB : 3 ≤ B) (hC : B < C)
    (hBC : B*C = 2*u^2+1) (hx : x^2 = B+A*C) (hy : y^2 = C+A*B)
    (hxn : 0 ≤ x) (hyn : 0 ≤ y) (hX : x = 2*D*X) (hY : y = 2*D*Y) : False := by
  have hu0 : 0 < u := by rw [hu]; exact mul_pos hD hk
  have huD : u ≤ D^2 := by
    have h := mul_nonneg hD.le (sub_nonneg.mpr hku)
    nlinarith only [hu,h]
  have hbcA : B*C = A+2 := by linarith
  have hsum : B+C < A-1 := by
    have hz := mul_pos (show 0 < B-2 by omega) (show 0 < C-2 by omega)
    nlinarith only [hz,hbcA,hB,hC]
  have ha0 : 0 < A := by omega
  have hxy0 : 0 ≤ x*y := mul_nonneg hxn hyn
  have hprod : (x*y)^2 = (A^2+1)*(B*C) + A*(B^2+C^2) := by
    rw [mul_pow,hx,hy]
    ring
  have hid : (x*y)^2 = B*C*(A-1)^2 + A*(B+C)^2 := by
    rw [hprod]
    ring
  have hsmallSq : (2*u)^2 < (x*y)^2 := by
    have hq : 0 ≤ B*C-1 := by linarith only [hbcA,ha0]
    have h1 := mul_nonneg (sq_nonneg A) hq
    have h2 := mul_nonneg ha0.le (add_nonneg (sq_nonneg B) (sq_nonneg C))
    nlinarith only [h1,h2,hprod,hA,hbcA,hsum,hB,hC,sq_nonneg (A-2)]
  have hlow : 2*u < x*y := by
    by_contra! hn
    have h := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 2*u+x*y by linarith only [hu0,hxy0])
    nlinarith only [h,hsmallSq]
  have hss : (B+C)^2 < (A-1)^2 := by
    have h := mul_pos (sub_pos.mpr hsum) (show 0 < A-1+(B+C) by omega)
    nlinarith only [h]
  have heqA : B*C+A = (2*u)^2 := by nlinarith only [hBC,hA]
  have hlargeSq : (x*y)^2 < (2*u*(A-1))^2 := by
    calc
      (x*y)^2 = B*C*(A-1)^2+A*(B+C)^2 := hid
      _ < B*C*(A-1)^2+A*(A-1)^2 := by
        linarith only [mul_lt_mul_of_pos_left hss ha0]
      _ = (B*C+A)*(A-1)^2 := by ring
      _ = (2*u*(A-1))^2 := by rw [heqA]; ring
  have hupp : x*y < 2*u*(A-1) := by
    by_contra! hn
    have hp : 0 ≤ 2*u*(A-1) := mul_nonneg (by omega) (by omega)
    have h := mul_nonneg (sub_nonneg.mpr hn) (add_nonneg hxy0 hp)
    nlinarith only [h,hlargeSq]
  have hfac : A ∣ (x*y-2*u)*(x*y+2*u) := by
    refine ⟨A*(B*C)+B^2+C^2-1, ?_⟩
    calc
      (x*y-2*u)*(x*y+2*u) = (x*y)^2-(2*u)^2 := by ring
      _ = (A^2+1)*(B*C) + A*(B^2+C^2) - (2*u)^2 := by rw [hprod]
      _ = A*(A*(B*C)+B^2+C^2-1) := by nlinarith only [hA,hBC]
  obtain ⟨s,t,hs,ht⟩ : ∃ s t : ℤ, (s=1 ∨ s= -1) ∧ x*y=A*t+s*(2*u) := by
    rcases hprime.dvd_mul.mp hfac with h | h
    · obtain ⟨t,ht⟩ := h
      exact ⟨1,t,Or.inl rfl,by linarith only [ht]⟩
    · obtain ⟨t,ht⟩ := h
      exact ⟨-1,t,Or.inr rfl,by linarith only [ht]⟩
  have hbound : -(2*u) ≤ s*(2*u) ∧ s*(2*u) ≤ 2*u := by
    rcases hs with h | h <;> rw [h] <;> constructor <;> linarith only [hu0]
  have hxy : x*y = 4*D^2*X*Y := by rw [hX,hY]; ring
  let w : ℤ := u^2*t-2*D^2*X*Y+s*u
  have htw : t = 2*w := by
    dsimp [w]
    have ha : (A+1)*t=(2*u^2)*t := by rw [hA]
    nlinarith only [ht,hxy,ha]
  have hwxy : x*y = 2*A*w+s*(2*u) := by rw [ht,htw]; ring
  have hw0 : 0 < w := by
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*A by omega) hn
    nlinarith only [h,hwxy,hbound.2,hlow]
  have hwu : w < u := by
    by_contra! hn
    have h := mul_nonneg (show 0 ≤ 2*A by omega) (sub_nonneg.mpr hn)
    nlinarith only [h,hwxy,hbound.1,hupp]
  have hcoef : 2*D^2*X*Y = A*w+s*u := by nlinarith only [hxy,hwxy]
  have hAD : A=2*(D*k)^2-1 := by rw [←hu]; linarith only [hA]
  rw [hAD] at hcoef
  have hmod : 2*D^2 ∣ w-s*u := by
    refine ⟨k^2*w-X*Y, ?_⟩
    nlinarith only [hcoef]
  have hM : 0 < 2*D^2 := by positivity
  rcases hs with rfl | hs
  · obtain ⟨z,hz⟩ := hmod
    apply no_small_multiple (2*D^2) (u-w) hM (by omega) (by omega)
    exact ⟨-z,by nlinarith only [hz]⟩
  · rw [hs] at hmod
    apply no_small_multiple (2*D^2) (w+u) hM (by omega) (by omega)
    simpa using hmod

theorem algebra (D k u A B C x y : ℕ)
    (hD : 0 < D) (hk : 0 < k) (hku : k ≤ D) (hu : u = D*k)
    (hA : A+1 = 2*u^2) (hprime : A.Prime) (hB : 3 ≤ B) (hC : B < C)
    (hBC : B*C = 2*u^2+1) (hx : x^2 = B+A*C) (hy : y^2 = C+A*B)
    (hdx : 2*D ∣ x) (hdy : 2*D ∣ y) : False := by
  obtain ⟨X,hX⟩ := hdx
  obtain ⟨Y,hY⟩ := hdy
  have hpz : Prime (A:ℤ) := by
    first | exact Nat.prime_iff_prime_int.mp hprime | exact_mod_cast hprime.prime | exact?
  exact algebra_int D k u A B C x y X Y (by exact_mod_cast hD) (by exact_mod_cast hk)
    (by exact_mod_cast hku) (by exact_mod_cast hu) (by exact_mod_cast hA) hpz
    (by exact_mod_cast hB) (by exact_mod_cast hC) (by exact_mod_cast hBC)
    (by exact_mod_cast hx) (by exact_mod_cast hy) (by positivity) (by positivity)
    (by exact_mod_cast hX) (by exact_mod_cast hY)

end A235334Descent

namespace A235334Review

private theorem evenRootsOfFour {x y : ℕ} (hfour : 4 ∣ x ^ 2 + y ^ 2) :
    2 ∣ x ∧ 2 ∣ y := by
  have hz : (x : ZMod 4) ^ 2 + (y : ZMod 4) ^ 2 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ 4).2 hfour
  have hfinite : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 = 0 → 2 * a = 0 ∧ 2 * b = 0 := by decide
  obtain ⟨hx, hy⟩ := hfinite _ _ hz
  have hdx : 4 ∣ 2 * x := (ZMod.natCast_eq_zero_iff _ 4).1 (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hx)
  have hdy : 4 ∣ 2 * y := (ZMod.natCast_eq_zero_iff _ 4).1 (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hy)
  constructor <;> omega

private theorem inertPrimeRoots {p x y : ℕ} (hp : p.Prime) (hmod : p % 4 = 3)
    (hdiv : p ∣ x ^ 2 + y ^ 2) : p ∣ x ∧ p ∣ y := by
  letI : Fact p.Prime := ⟨hp⟩
  have hz : (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ p).2 hdiv
  have hneg : (x : ZMod p) ^ 2 = -(y : ZMod p) ^ 2 := by linear_combination hz
  constructor
  · apply (ZMod.natCast_eq_zero_iff _ p).mp
    by_contra hn
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq hn hneg) hmod
  · apply (ZMod.natCast_eq_zero_iff _ p).mp
    by_contra hn
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hn hneg) hmod

/-- Strip one prime from the common square divisor, including the ramified prime two. -/
private theorem inertSquareRoots (D : ℕ) :
    0 < D → (∀ p : ℕ, p.Prime → p ∣ D → p = 2 ∨ p % 4 = 3) →
    ∀ x y t : ℕ, x ^ 2 + y ^ 2 = 4 * D ^ 2 * t → 2 * D ∣ x ∧ 2 * D ∣ y := by
  induction D using induction_on_primes with
  | zero => intro h; omega
  | one =>
    intro _ _ x y t heq
    have hfour : 4 ∣ x ^ 2 + y ^ 2 := ⟨t, by simpa using heq⟩
    simpa using evenRootsOfFour hfour
  | prime_mul p d hp ih =>
    intro hdpos hallowed x y t heq
    have hpp := hp.pos
    have hd : 0 < d := by
      by_contra! hn
      have hd0 : d = 0 := by omega
      rw [hd0, Nat.mul_zero] at hdpos
      omega
    have hpdiv : p ∣ p * d := ⟨d, rfl⟩
    have hcoords : p ∣ x ∧ p ∣ y := by
      rcases hallowed p hp hpdiv with hp2 | hm
      · subst p
        exact evenRootsOfFour ⟨(2 * d) ^ 2 * t, by rw [heq]; ring⟩
      · apply inertPrimeRoots hp hm
        exact ⟨4 * p * d ^ 2 * t, by rw [heq]; ring⟩
    obtain ⟨a, ha⟩ := hcoords.1
    obtain ⟨b, hb⟩ := hcoords.2
    have reduced : a ^ 2 + b ^ 2 = 4 * d ^ 2 * t := by
      apply Nat.mul_left_cancel (show 0 < p ^ 2 by positivity)
      calc
        p ^ 2 * (a ^ 2 + b ^ 2) = x ^ 2 + y ^ 2 := by rw [ha, hb]; ring
        _ = p ^ 2 * (4 * d ^ 2 * t) := by rw [heq]; ring
    have hddiv : d ∣ p * d := ⟨p, Nat.mul_comm p d⟩
    obtain ⟨hdx, hdy⟩ := ih hd (fun q hq hqd => hallowed q hq (hqd.trans hddiv)) a b t reduced
    obtain ⟨m, hm⟩ := hdx
    obtain ⟨n, hn⟩ := hdy
    exact ⟨⟨m, by rw [ha, hm]; ring⟩, ⟨n, by rw [hb, hn]; ring⟩⟩

end A235334Review

namespace A235334Review

/-- The larger normalized factor is prime if the chosen inert part dominates its cofactor. -/
theorem largerPrimeOfInertPart (D k : ℕ) (hD : 0 < D) (hk : 0 < k) (hsize : k ≤ D)
    (hinert : ∀ p : ℕ, p.Prime → p ∣ D → p = 2 ∨ p % 4 = 3)
    (hap : (2 * (D * k) ^ 2 - 1).Prime)
    (hall : ∀ a b : ℕ, 0 < a → 0 < b →
      a * b = (2 * (D * k) ^ 2 - 1) * (2 * (D * k) ^ 2 + 1) → IsSquare (a + b)) :
    (2 * (D * k) ^ 2 + 1).Prime := by
  let u := D * k
  let A := 2 * u ^ 2 - 1
  let Q := 2 * u ^ 2 + 1
  change A.Prime at hap
  change ∀ a b : ℕ, 0 < a → 0 < b → a * b = A * Q → IsSquare (a + b) at hall
  change Q.Prime
  have hup : 0 < u := Nat.mul_pos hD hk
  have hus : 0 < u ^ 2 := by positivity
  have hA1 : A + 1 = 2 * u ^ 2 := by dsimp [A]; omega
  have hAp := hap.pos
  have hQ2 : 2 ≤ Q := by dsimp [Q]; omega
  have hQp : 0 < Q := by omega
  have hQodd : ¬ 2 ∣ Q := by dsimp [Q]; omega
  have hsf := squarefree (A * Q) (Nat.mul_pos hAp hQp) hall
  by_contra hnp
  let B := Q.minFac
  have hpB : B.Prime := Nat.minFac_prime (by omega : Q ≠ 1)
  have hBmin : B < Q := (Nat.not_prime_iff_minFac_lt hQ2).mp hnp
  have hBdiv : B ∣ Q := Nat.minFac_dvd Q
  obtain ⟨C, hCQ⟩ := hBdiv
  have hBC : B * C = Q := hCQ.symm
  have hCdiv : C ∣ Q := ⟨B, hCQ.trans (Nat.mul_comm B C)⟩
  have hBodd : ¬ 2 ∣ B := fun h => hQodd (h.trans ⟨C, hCQ⟩)
  have hCodd : ¬ 2 ∣ C := fun h => hQodd (h.trans hCdiv)
  have hB3 : 3 ≤ B := by have := hpB.two_le; omega
  have hC2 : 2 ≤ C := by
    by_contra! hn
    have h01 : C = 0 ∨ C = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0, Nat.mul_zero] at hBC
      omega
    · rw [h1, Nat.mul_one] at hBC
      omega
  have hBCle : B ≤ C := Nat.minFac_le_of_dvd hC2 hCdiv
  have hne : B ≠ C := by
    intro he
    apply Nat.squarefree_iff_prime_squarefree.mp hsf B hpB
    refine ⟨A, ?_⟩
    calc
      A * Q = A * (B * C) := by rw [hBC]
      _ = B * B * A := by rw [← he]; ring
  have hlt : B < C := by omega
  have hBp : 0 < B := by omega
  have hCp : 0 < C := by omega
  obtain ⟨x, hx0⟩ := hall B (A * C) hBp (Nat.mul_pos hAp hCp) (by rw [← hBC]; ring)
  obtain ⟨y, hy0⟩ := hall C (A * B) hCp (Nat.mul_pos hAp hBp) (by rw [← hBC]; ring)
  have hx : x ^ 2 = B + A * C := by simpa only [sq] using hx0.symm
  have hy : y ^ 2 = C + A * B := by simpa only [sq] using hy0.symm
  have hsumEven : 2 ∣ B + C := by omega
  obtain ⟨t, ht⟩ := hsumEven
  have hsum : x ^ 2 + y ^ 2 = 4 * D ^ 2 * (k ^ 2 * t) := by
    calc
      x ^ 2 + y ^ 2 = (A + 1) * (B + C) := by rw [hx, hy]; ring
      _ = 4 * D ^ 2 * (k ^ 2 * t) := by rw [hA1, ht]; dsimp [u]; ring
  obtain ⟨hdx, hdy⟩ := inertSquareRoots D hD hinert x y (k ^ 2 * t) hsum
  exact A235334Descent.algebra D k u A B C x y hD hk hsize rfl hA1 hap hB3 hlt hBC hx hy hdx hdy

end A235334Review

#check (_root_.A235334Review.largerPrimeOfInertPart :
  ∀ D k : ℕ, 0 < D → 0 < k → k ≤ D →
    (∀ p : ℕ, p.Prime → p ∣ D → p = 2 ∨ p % 4 = 3) →
    (2 * (D * k) ^ 2 - 1).Prime →
    (∀ a b : ℕ, 0 < a → 0 < b →
      a * b = (2 * (D * k) ^ 2 - 1) * (2 * (D * k) ^ 2 + 1) →
      IsSquare (a + b)) →
    (2 * (D * k) ^ 2 + 1).Prime)
#print axioms _root_.A235334Review.largerPrimeOfInertPart

namespace A235334Wide

theorem descend (D k u A B C x y X Y z : ℤ)
    (hD : 0 < D) (hk : 0 < k) (hu : u = D*k)
    (hA : A+1 = 2*u^2) (hprime : Prime A) (hB : 3 ≤ B) (hC : B < C)
    (hBC : B*C = 2*u^2+1) (hx : x^2 = B+A*C) (hy : y^2 = C+A*B)
    (hxn : 0 ≤ x) (hyn : 0 ≤ y) (hX : x = 2*D*X) (hY : y = 2*D*Y)
    (hZ : C-B=2*D^2*z) :
    ∃ s v j : ℤ, (s=1 ∨ s= -1) ∧ 0<v ∧ v<k ∧ j≠0 ∧ v=s*k+2*D*j ∧
      (-k < D*j ∧ D*j < k) ∧ z^2+4*j^2=k^2*(2*v^2-k^2) := by
  have hu0 : 0 < u := by rw [hu]; exact mul_pos hD hk
  have hbcA : B*C = A+2 := by linarith
  have hsum : B+C < A-1 := by
    have hz := mul_pos (show 0 < B-2 by omega) (show 0 < C-2 by omega)
    nlinarith only [hz,hbcA,hB,hC]
  have ha0 : 0 < A := by omega
  have hxy0 : 0 ≤ x*y := mul_nonneg hxn hyn
  have hprod : (x*y)^2 = (A^2+1)*(B*C) + A*(B^2+C^2) := by
    rw [mul_pow,hx,hy]
    ring
  have hid : (x*y)^2 = B*C*(A-1)^2 + A*(B+C)^2 := by
    rw [hprod]
    ring
  have hsmallSq : (2*u)^2 < (x*y)^2 := by
    have hq : 0 ≤ B*C-1 := by linarith only [hbcA,ha0]
    have h1 := mul_nonneg (sq_nonneg A) hq
    have h2 := mul_nonneg ha0.le (add_nonneg (sq_nonneg B) (sq_nonneg C))
    nlinarith only [h1,h2,hprod,hA,hbcA,hsum,hB,hC,sq_nonneg (A-2)]
  have hlow : 2*u < x*y := by
    by_contra! hn
    have h := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 2*u+x*y by linarith only [hu0,hxy0])
    nlinarith only [h,hsmallSq]
  have hss : (B+C)^2 < (A-1)^2 := by
    have h := mul_pos (sub_pos.mpr hsum) (show 0 < A-1+(B+C) by omega)
    nlinarith only [h]
  have heqA : B*C+A = (2*u)^2 := by nlinarith only [hBC,hA]
  have hlargeSq : (x*y)^2 < (2*u*(A-1))^2 := by
    calc
      (x*y)^2 = B*C*(A-1)^2+A*(B+C)^2 := hid
      _ < B*C*(A-1)^2+A*(A-1)^2 := by
        linarith only [mul_lt_mul_of_pos_left hss ha0]
      _ = (B*C+A)*(A-1)^2 := by ring
      _ = (2*u*(A-1))^2 := by rw [heqA]; ring
  have hupp : x*y < 2*u*(A-1) := by
    by_contra! hn
    have hp : 0 ≤ 2*u*(A-1) := mul_nonneg (by omega) (by omega)
    have h := mul_nonneg (sub_nonneg.mpr hn) (add_nonneg hxy0 hp)
    nlinarith only [h,hlargeSq]
  have hfac : A ∣ (x*y-2*u)*(x*y+2*u) := by
    refine ⟨A*(B*C)+B^2+C^2-1, ?_⟩
    calc
      (x*y-2*u)*(x*y+2*u) = (x*y)^2-(2*u)^2 := by ring
      _ = (A^2+1)*(B*C) + A*(B^2+C^2) - (2*u)^2 := by rw [hprod]
      _ = A*(A*(B*C)+B^2+C^2-1) := by nlinarith only [hA,hBC]
  obtain ⟨s,t,hs,ht⟩ : ∃ s t : ℤ, (s=1 ∨ s= -1) ∧ x*y=A*t+s*(2*u) := by
    rcases hprime.dvd_mul.mp hfac with h | h
    · obtain ⟨t,ht⟩ := h
      exact ⟨1,t,Or.inl rfl,by linarith only [ht]⟩
    · obtain ⟨t,ht⟩ := h
      exact ⟨-1,t,Or.inr rfl,by linarith only [ht]⟩
  have hbound : -(2*u) ≤ s*(2*u) ∧ s*(2*u) ≤ 2*u := by
    rcases hs with h | h <;> rw [h] <;> constructor <;> linarith only [hu0]
  have hxy : x*y = 4*D^2*X*Y := by rw [hX,hY]; ring
  let w : ℤ := u^2*t-2*D^2*X*Y+s*u
  have htw : t = 2*w := by
    dsimp [w]
    have ha : (A+1)*t=(2*u^2)*t := by rw [hA]
    nlinarith only [ht,hxy,ha]
  have hwxy : x*y = 2*A*w+s*(2*u) := by rw [ht,htw]; ring
  have hw0 : 0 < w := by
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*A by omega) hn
    nlinarith only [h,hwxy,hbound.2,hlow]
  have hwu : w < u := by
    by_contra! hn
    have h := mul_nonneg (show 0 ≤ 2*A by omega) (sub_nonneg.mpr hn)
    nlinarith only [h,hwxy,hbound.1,hupp]
  have hcoef : 2*D^2*X*Y = A*w+s*u := by nlinarith only [hxy,hwxy]
  have hAD : A=2*(D*k)^2-1 := by rw [←hu]; linarith only [hA]
  rw [hAD] at hcoef
  have hmod : 2*D^2 ∣ w-s*u := by
    refine ⟨k^2*w-X*Y, ?_⟩
    nlinarith only [hcoef]
  obtain ⟨j,hj⟩ := hmod
  let v := s*k+2*D*j
  have hvj : v=s*k+2*D*j := rfl
  have hdv : w=D*v := by
    dsimp [v]
    rw [hu] at hj
    nlinarith only [hj]
  have hv0 : 0 < v := by
    by_contra! hn
    have hz := mul_nonpos_of_nonneg_of_nonpos hD.le hn
    linarith only [hdv,hw0,hz]
  have hvk : v < k := by
    by_contra! hn
    have hz := mul_nonneg hD.le (sub_nonneg.mpr hn)
    nlinarith only [hdv,hu,hwu,hz]
  have hjs : j ≠ 0 := by
    intro hz
    rw [hz] at hvj
    rcases hs with he | he <;> rw [he] at hvj <;> nlinarith only [hvj,hv0,hvk,hk]
  have hsk : -k ≤ s*k ∧ s*k ≤ k := by
    rcases hs with he | he <;> rw [he] <;> constructor <;> linarith only [hk]
  have hjb : -k < D*j ∧ D*j < k := by
    constructor <;> nlinarith only [hvj,hv0,hvk,hk,hsk.1,hsk.2]
  have hplus : (x*y)^2 = B*C*(A+1)^2+A*(C-B)^2 := by rw [hprod]; ring
  have heq : (2*A*w+s*(2*u))^2 = (A+2)*(A+1)^2+A*(2*D^2*z)^2 := by
    rw [←hwxy,←hbcA,←hZ]
    exact hplus
  have hAu : A=2*u^2-1 := by linarith only [hA]
  have hfactor : 4*A*(A*w^2+2*s*u*w-(u^2*(u^2+1)+(D^2*z)^2)) = 0 := by
    calc
      _ = (2*A*w+s*(2*u))^2-((A+2)*(A+1)^2+A*(2*D^2*z)^2) := by
        rw [hAu]
        rcases hs with he | he <;> rw [he] <;> ring
      _ = 0 := sub_eq_zero.mpr heq
  have hred : A*w^2+2*s*u*w = u^2*(u^2+1)+(D^2*z)^2 := by
    rcases mul_eq_zero.mp hfactor with hz | hz
    · nlinarith only [hz,ha0]
    · exact sub_eq_zero.mp hz
  have hbase : (D^2*z)^2+(w-s*u)^2 = u^2*(2*w^2-u^2) := by
    rw [hAu] at hred
    rcases hs with he | he <;> rw [he] at hred ⊢ <;> nlinarith only [hred]
  rw [hj,hu,hdv] at hbase
  have hnorm : D^4*(z^2+4*j^2-k^2*(2*v^2-k^2))=0 := by nlinarith only [hbase]
  have hcircle : z^2+4*j^2 = k^2*(2*v^2-k^2) := by
    rcases mul_eq_zero.mp hnorm with hz | hz
    · exact (pow_ne_zero 4 hD.ne' hz).elim
    · exact sub_eq_zero.mp hz
  exact ⟨s,v,j,hs,hv0,hvk,hjs,hvj,hjb,hcircle⟩

end A235334Wide


namespace A235334Wide

private theorem rootSize {D k u A B C x X z : ℤ} (hD : 0 < D) (hu : u = D * k)
    (hA : A + 1 = 2 * u ^ 2) (hB : 3 ≤ B) (hC : B < C)
    (hBC : B * C = 2 * u ^ 2 + 1) (hx : x ^ 2 = B + A * C) (hX : x = 2 * D * X)
    (hZ : C - B = 2 * D ^ 2 * z) : 0 < z ∧ 2 * D * z < k ^ 2 := by
  have hD2 : 0 < 2 * D ^ 2 := by positivity
  have hz : 0 < z := by
    by_contra! hz0
    have h := mul_nonpos_of_nonneg_of_nonpos hD2.le hz0
    linarith only [h, hZ, hC]
  have hAs : A = 2 * u ^ 2 - 1 := by linarith only [hA]
  have hBx : B * x ^ 2 = B ^ 2 + 4 * u ^ 4 - 1 := by
    calc
      B * x ^ 2 = B ^ 2 + A * (B * C) := by rw [hx]; ring
      _ = B ^ 2 + 4 * u ^ 4 - 1 := by rw [hAs, hBC]; ring
  let q := B * X ^ 2 - D ^ 2 * k ^ 4
  have hqeq : B ^ 2 - 1 = 4 * D ^ 2 * q := by
    dsimp [q]
    rw [hX, hu] at hBx
    nlinarith only [hBx]
  have hBsq : 0 < B ^ 2 - 1 := by
    have h := mul_pos (show 0 < B - 1 by omega) (show 0 < B + 1 by omega)
    nlinarith only [h]
  have hqpos : 0 < q := by
    by_contra! hq0
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * D ^ 2 by positivity) hq0
    linarith only [h, hqeq, hBsq]
  have hBbig : 2 * D < B := by
    by_contra! hBsmall
    have h1 := mul_nonneg (show 0 ≤ 4 * D ^ 2 by positivity) (show 0 ≤ q - 1 by omega)
    have h2 := mul_nonneg (sub_nonneg.mpr hBsmall) (show 0 ≤ 2 * D + B by omega)
    nlinarith only [hqeq, h1, h2]
  have hrel : 2 * D ^ 2 * (B * z) = 2 * D ^ 2 * k ^ 2 + 1 - B ^ 2 := by
    calc
      2 * D ^ 2 * (B * z) = B * (C - B) := by rw [hZ]; ring
      _ = B * C - B ^ 2 := by ring
      _ = 2 * D ^ 2 * k ^ 2 + 1 - B ^ 2 := by rw [hBC, hu]; ring
  have hsmall : B * z < k ^ 2 := by
    by_contra! hle
    have h := mul_nonneg hD2.le (sub_nonneg.mpr hle)
    nlinarith only [h, hrel, hBsq]
  exact ⟨hz, lt_trans (mul_lt_mul_of_pos_right hBbig hz) hsmall⟩

private theorem gapRange {D k v j z : ℤ} (hD : 16 ≤ D) (hk : 0 < k) (hkD : k ≤ 8 * D)
    (hz : 0 < z) (hsmall : 2 * D * z < k ^ 2) (hjlo : -k < D * j) (hjhi : D * j < k)
    (hcircle : z ^ 2 + 4 * j ^ 2 = k ^ 2 * (2 * v ^ 2 - k ^ 2)) :
    0 < 2 * v ^ 2 - k ^ 2 ∧ 2 * v ^ 2 - k ^ 2 < 17 := by
  let g := 2 * v ^ 2 - k ^ 2
  change 0 < g ∧ g < 17
  change z ^ 2 + 4 * j ^ 2 = k ^ 2 * g at hcircle
  have hDpos : 0 < D := by omega
  have hgp : 0 < g := by
    by_contra! hnon
    have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) hnon
    have hzz : 0 < z ^ 2 := by positivity
    nlinarith only [hh, hcircle, hzz, sq_nonneg j]
  have zbound : (2 * D * z) ^ 2 < k ^ 4 := by
    have h := mul_pos (sub_pos.mpr hsmall) (show 0 < k ^ 2 + 2 * D * z by positivity)
    nlinarith only [h]
  have jbound : D ^ 2 * j ^ 2 < k ^ 2 := by
    have h := mul_pos (show 0 < k - D * j by omega) (show 0 < k + D * j by omega)
    nlinarith only [h]
  have scaled : k ^ 2 * (4 * D ^ 2 * g) < k ^ 2 * (k ^ 2 + 16) := by
    calc
      k ^ 2 * (4 * D ^ 2 * g) = 4 * D ^ 2 * (z ^ 2 + 4 * j ^ 2) := by rw [hcircle]; ring
      _ < k ^ 2 * (k ^ 2 + 16) := by nlinarith only [zbound, jbound]
  have gb : 4 * D ^ 2 * g < k ^ 2 + 16 := by
    by_contra! hg
    have hh := mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hg)
    nlinarith only [scaled, hh]
  have ratio : k ^ 2 + 16 ≤ 68 * D ^ 2 := by
    have h1 := mul_nonneg (show 0 ≤ 8 * D - k by omega) (show 0 ≤ 8 * D + k by omega)
    have h2 := mul_nonneg (show 0 ≤ D - 2 by omega) (show 0 ≤ D + 2 by omega)
    nlinarith only [h1, h2]
  refine ⟨hgp, ?_⟩
  by_contra! hge
  have h := mul_nonneg (show 0 ≤ 4 * D ^ 2 by positivity) (sub_nonneg.mpr hge)
  nlinarith only [gb, ratio, h]

end A235334Wide


namespace A235334Wide

private theorem oddSquareEight (a : ℤ) (ha : Odd a) :
    ∃ q : ℤ, a ^ 2 = 8 * q + 1 := by
  obtain ⟨b, hb⟩ := ha
  rcases (show b = 2 * (b / 2) ∨ b = 2 * (b / 2) + 1 by omega) with h | h
  · refine ⟨2 * (b / 2) ^ 2 + b / 2, ?_⟩
    have he : a = 4 * (b / 2) + 1 := by omega
    rw [he]
    ring
  · refine ⟨2 * (b / 2) ^ 2 + 3 * (b / 2) + 1, ?_⟩
    have he : a = 4 * (b / 2) + 3 := by omega
    rw [he]
    ring

private theorem sqAbs (a : ℤ) : |a| ^ 2 = a ^ 2 := by
  rcases le_or_gt 0 a with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    ring

theorem wideSquareGap {k D v j z g : ℤ}
    (hk : 0 < k) (hD : 16 ≤ D) (hkd : k ≤ 8 * D)
    (hok : Odd k) (hov : Odd v) (hj : j ≠ 0) (hDjk : D * |j| < k)
    (heq : z ^ 2 + 4 * j ^ 2 = k ^ 2 * g) (hg : g = 2 * v ^ 2 - k ^ 2)
    (hgp : 0 < g) (hgl : g < 17) : False := by
  obtain ⟨a, ha⟩ := oddSquareEight k hok
  obtain ⟨b, hb⟩ := oddSquareEight v hov
  have hcases : g = 1 ∨ g = 9 := by omega
  obtain ⟨t, ht, hgt⟩ : ∃ t : ℤ, 1 ≤ t ∧ g = t ^ 2 := by
    rcases hcases with h | h
    · exact ⟨1, by norm_num, by simpa using h⟩
    · exact ⟨3, by norm_num, by norm_num [h]⟩
  have hj8 : |j| < 8 := by
    by_contra! h
    have hp := mul_nonneg (show 0 ≤ D by omega) (show 0 ≤ |j| - 8 by omega)
    nlinarith only [hp, hDjk, hkd]
  have hm := mul_nonneg (show 0 ≤ D - 2 * |j| by omega) (abs_nonneg j)
  have hjk : 2 * |j| ^ 2 < k := by nlinarith only [hm, hDjk]
  rw [sqAbs j] at hjk
  have hsmall : 4 * j ^ 2 ≤ 2 * k - 2 := by omega
  let w := k * t
  have hw : k ≤ w := by
    dsimp [w]
    nlinarith only [mul_nonneg (le_of_lt hk) (show 0 ≤ t - 1 by omega)]
  have hsum : z ^ 2 + 4 * j ^ 2 = w ^ 2 := by
    rw [heq, hgt]
    dsimp [w]
    ring
  have hbot : (w - 1) ^ 2 < z ^ 2 := by nlinarith only [hsum, hsmall, hw]
  have hjabs : 0 < |j| := abs_pos.mpr hj
  have htop : z ^ 2 < w ^ 2 := by
    nlinarith only [hsum, sqAbs j, mul_pos hjabs hjabs]
  have hzabs := sqAbs z
  have hza := abs_nonneg z
  by_cases hz : |z| ≤ w - 1
  · have hm' := mul_nonneg (show 0 ≤ w - 1 - |z| by omega)
        (show 0 ≤ w - 1 + |z| by omega)
    nlinarith only [hm', hzabs, hbot]
  · have hm' := mul_nonneg (show 0 ≤ |z| - w by omega)
        (show 0 ≤ |z| + w by omega)
    nlinarith only [hm', hzabs, htop]

end A235334Wide


namespace A235334Wide

private theorem algebraInt (D k u A B C x y X Y : ℤ)
    (hD : 16 ≤ D) (hk : 0 < k) (hsize : k ≤ 8 * D) (hok : Odd k) (hu : u = D * k)
    (hA : A + 1 = 2 * u ^ 2) (hprime : Prime A) (hB : 3 ≤ B) (hC : B < C)
    (hBC : B * C = 2 * u ^ 2 + 1) (hx : x ^ 2 = B + A * C) (hy : y ^ 2 = C + A * B)
    (hxn : 0 ≤ x) (hyn : 0 ≤ y) (hX : x = 2 * D * X) (hY : y = 2 * D * Y) : False := by
  have hDp : 0 < D := by omega
  let z := k ^ 2 * C - 2 * X ^ 2
  have hZ : C - B = 2 * D ^ 2 * z := by
    have hAs : A = 2 * u ^ 2 - 1 := by linarith only [hA]
    have eqx := hx
    rw [hX, hAs, hu] at eqx
    dsimp [z]
    nlinarith only [eqx]
  obtain ⟨hz, hsmall⟩ := rootSize hDp hu hA hB hC hBC hx hX hZ
  obtain ⟨s, v, j, hs, hvp, hvlt, hj, hv, ⟨hjlo, hjhi⟩, hcircle⟩ :=
    descend D k u A B C x y X Y z hDp hk hu hA hprime hB hC hBC hx hy hxn hyn hX hY hZ
  obtain ⟨hgp, hgl⟩ := gapRange hD hk hsize hz hsmall hjlo hjhi hcircle
  have hov : Odd v := by
    obtain ⟨a, ha⟩ := hok
    rcases hs with hs | hs
    · refine ⟨a + D * j, ?_⟩
      rw [hv, hs, ha]
      ring
    · refine ⟨-a - 1 + D * j, ?_⟩
      rw [hv, hs, ha]
      ring
  have hjabs : D * |j| < k := by
    have h := abs_lt.mpr ⟨hjlo, hjhi⟩
    simpa only [abs_mul, abs_of_pos hDp] using h
  exact wideSquareGap hk hD hsize hok hov hj hjabs hcircle rfl hgp hgl

theorem algebra (D k u A B C x y : ℕ)
    (hD : 16 ≤ D) (hk : 0 < k) (hsize : k ≤ 8 * D) (hok : Odd k) (hu : u = D * k)
    (hA : A + 1 = 2 * u ^ 2) (hprime : A.Prime) (hB : 3 ≤ B) (hC : B < C)
    (hBC : B * C = 2 * u ^ 2 + 1) (hx : x ^ 2 = B + A * C) (hy : y ^ 2 = C + A * B)
    (hdx : 2 * D ∣ x) (hdy : 2 * D ∣ y) : False := by
  obtain ⟨X, hX⟩ := hdx
  obtain ⟨Y, hY⟩ := hdy
  obtain ⟨a, ha⟩ := hok
  have hokz : Odd (k : ℤ) := ⟨(a : ℤ), by exact_mod_cast ha⟩
  have hpz : Prime (A : ℤ) := Nat.prime_iff_prime_int.mp hprime
  exact algebraInt D k u A B C x y X Y (by exact_mod_cast hD) (by exact_mod_cast hk)
    (by exact_mod_cast hsize) hokz (by exact_mod_cast hu) (by exact_mod_cast hA) hpz
    (by exact_mod_cast hB) (by exact_mod_cast hC) (by exact_mod_cast hBC)
    (by exact_mod_cast hx) (by exact_mod_cast hy) (by positivity) (by positivity)
    (by exact_mod_cast hX) (by exact_mod_cast hY)

end A235334Wide


namespace A235334Review

/-- The larger normalized factor is prime for an odd cofactor at most eight times the chosen inert part. -/
theorem largerPrimeOfInertPartWide (D k : ℕ) (hD16 : 16 ≤ D) (hk : 0 < k) (hsize : k ≤ 8 * D) (hok : Odd k)
    (hinert : ∀ p : ℕ, p.Prime → p ∣ D → p = 2 ∨ p % 4 = 3)
    (hap : (2 * (D * k) ^ 2 - 1).Prime)
    (hall : ∀ a b : ℕ, 0 < a → 0 < b →
      a * b = (2 * (D * k) ^ 2 - 1) * (2 * (D * k) ^ 2 + 1) → IsSquare (a + b)) :
    (2 * (D * k) ^ 2 + 1).Prime := by
  have hD : 0 < D := by omega
  let u := D * k
  let A := 2 * u ^ 2 - 1
  let Q := 2 * u ^ 2 + 1
  change A.Prime at hap
  change ∀ a b : ℕ, 0 < a → 0 < b → a * b = A * Q → IsSquare (a + b) at hall
  change Q.Prime
  have hup : 0 < u := Nat.mul_pos hD hk
  have hus : 0 < u ^ 2 := by positivity
  have hA1 : A + 1 = 2 * u ^ 2 := by dsimp [A]; omega
  have hAp := hap.pos
  have hQ2 : 2 ≤ Q := by dsimp [Q]; omega
  have hQp : 0 < Q := by omega
  have hQodd : ¬ 2 ∣ Q := by dsimp [Q]; omega
  have hsf := squarefree (A * Q) (Nat.mul_pos hAp hQp) hall
  by_contra hnp
  let B := Q.minFac
  have hpB : B.Prime := Nat.minFac_prime (by omega : Q ≠ 1)
  have hBmin : B < Q := (Nat.not_prime_iff_minFac_lt hQ2).mp hnp
  have hBdiv : B ∣ Q := Nat.minFac_dvd Q
  obtain ⟨C, hCQ⟩ := hBdiv
  have hBC : B * C = Q := hCQ.symm
  have hCdiv : C ∣ Q := ⟨B, hCQ.trans (Nat.mul_comm B C)⟩
  have hBodd : ¬ 2 ∣ B := fun h => hQodd (h.trans ⟨C, hCQ⟩)
  have hCodd : ¬ 2 ∣ C := fun h => hQodd (h.trans hCdiv)
  have hB3 : 3 ≤ B := by have := hpB.two_le; omega
  have hC2 : 2 ≤ C := by
    by_contra! hn
    have h01 : C = 0 ∨ C = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0, Nat.mul_zero] at hBC
      omega
    · rw [h1, Nat.mul_one] at hBC
      omega
  have hBCle : B ≤ C := Nat.minFac_le_of_dvd hC2 hCdiv
  have hne : B ≠ C := by
    intro he
    apply Nat.squarefree_iff_prime_squarefree.mp hsf B hpB
    refine ⟨A, ?_⟩
    calc
      A * Q = A * (B * C) := by rw [hBC]
      _ = B * B * A := by rw [← he]; ring
  have hlt : B < C := by omega
  have hBp : 0 < B := by omega
  have hCp : 0 < C := by omega
  obtain ⟨x, hx0⟩ := hall B (A * C) hBp (Nat.mul_pos hAp hCp) (by rw [← hBC]; ring)
  obtain ⟨y, hy0⟩ := hall C (A * B) hCp (Nat.mul_pos hAp hBp) (by rw [← hBC]; ring)
  have hx : x ^ 2 = B + A * C := by simpa only [sq] using hx0.symm
  have hy : y ^ 2 = C + A * B := by simpa only [sq] using hy0.symm
  have hsumEven : 2 ∣ B + C := by omega
  obtain ⟨t, ht⟩ := hsumEven
  have hsum : x ^ 2 + y ^ 2 = 4 * D ^ 2 * (k ^ 2 * t) := by
    calc
      x ^ 2 + y ^ 2 = (A + 1) * (B + C) := by rw [hx, hy]; ring
      _ = 4 * D ^ 2 * (k ^ 2 * t) := by rw [hA1, ht]; dsimp [u]; ring
  obtain ⟨hdx, hdy⟩ := inertSquareRoots D hD hinert x y (k ^ 2 * t) hsum
  exact A235334Wide.algebra D k u A B C x y hD16 hk hsize hok rfl hA1 hap hB3 hlt hBC hx hy hdx hdy

end A235334Review

#check (_root_.A235334Review.largerPrimeOfInertPartWide :
  ∀ D k : ℕ, 16 ≤ D → 0 < k → k ≤ 8 * D → Odd k →
    (∀ p : ℕ, p.Prime → p ∣ D → p = 2 ∨ p % 4 = 3) →
    (2 * (D * k) ^ 2 - 1).Prime →
    (∀ a b : ℕ, 0 < a → 0 < b →
      a * b = (2 * (D * k) ^ 2 - 1) * (2 * (D * k) ^ 2 + 1) →
      IsSquare (a + b)) →
    (2 * (D * k) ^ 2 + 1).Prime)
#print axioms _root_.A235334Review.largerPrimeOfInertPartWide

namespace A235334Wide

private theorem oddResidueData (D k u A B C x y X Y : ℤ)
    (hDp : 0 < D) (hk : 0 < k) (hDo : Odd D) (hko : Odd k) (hu : u = D * k)
    (hA : A + 1 = 2 * u ^ 2) (hprime : Prime A) (hB : 3 ≤ B) (hC : B < C)
    (hBC : B * C = 2 * u ^ 2 + 1) (hx : x ^ 2 = B + A * C) (hy : y ^ 2 = C + A * B)
    (hxn : 0 ≤ x) (hyn : 0 ≤ y) (hX : x = 2 * D * X) (hY : y = 2 * D * Y) :
    ∃ g m : ℤ, 0 < g ∧ 4 * D ^ 2 * g < k ^ 2 + 16 ∧ g = k ^ 2 + 16 * D * m := by
  let z := k ^ 2 * C - 2 * X ^ 2
  have hZ : C - B = 2 * D ^ 2 * z := by
    have hAs : A = 2 * u ^ 2 - 1 := by linarith only [hA]
    have eqx := hx
    rw [hX, hAs, hu] at eqx
    dsimp [z]
    nlinarith only [eqx]
  obtain ⟨hz, hsmall⟩ := rootSize hDp hu hA hB hC hBC hx hX hZ
  obtain ⟨s, v, j, hs, hvp, hvlt, hj, hv, ⟨hjlo, hjhi⟩, hcircle⟩ :=
    descend D k u A B C x y X Y z hDp hk hu hA hprime hB hC hBC hx hy hxn hyn hX hY hZ
  let g := 2 * v ^ 2 - k ^ 2
  change z ^ 2 + 4 * j ^ 2 = k ^ 2 * g at hcircle
  have hDpos := hDp
  have hgp : 0 < g := by
    by_contra! hnon
    have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) hnon
    have hzz : 0 < z ^ 2 := by positivity
    nlinarith only [hh, hcircle, hzz, sq_nonneg j]
  have zbound : (2 * D * z) ^ 2 < k ^ 4 := by
    have h := mul_pos (sub_pos.mpr hsmall) (show 0 < k ^ 2 + 2 * D * z by positivity)
    nlinarith only [h]
  have jbound : D ^ 2 * j ^ 2 < k ^ 2 := by
    have h := mul_pos (show 0 < k - D * j by omega) (show 0 < k + D * j by omega)
    nlinarith only [h]
  have scaled : k ^ 2 * (4 * D ^ 2 * g) < k ^ 2 * (k ^ 2 + 16) := by
    calc
      k ^ 2 * (4 * D ^ 2 * g) = 4 * D ^ 2 * (z ^ 2 + 4 * j ^ 2) := by rw [hcircle]; ring
      _ < k ^ 2 * (k ^ 2 + 16) := by nlinarith only [zbound, jbound]
  have gb : 4 * D ^ 2 * g < k ^ 2 + 16 := by
    by_contra! hg
    have hh := mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hg)
    nlinarith only [scaled, hh]
  have hpar : ∃ q : ℤ, j = 2*q ∨ j = 2*q+1 := ⟨j/2, by omega⟩
  have heven : Even (s*k*j + D*j^2) := by
    obtain ⟨q, hq | hq⟩ := hpar
    · refine ⟨q*(s*k+D*j), ?_⟩
      rw [hq]
      ring
    · obtain ⟨a, ha⟩ := hko
      obtain ⟨b, hb⟩ := hDo
      rcases hs with he | he
      · refine ⟨j*(a+b*j+q+1), ?_⟩
        rw [he, ha, hb, hq]
        ring
      · refine ⟨j*(-a+b*j+q), ?_⟩
        rw [he, ha, hb, hq]
        ring
  obtain ⟨m, hm⟩ := heven
  refine ⟨g, m, hgp, gb, ?_⟩
  calc
    g = k^2 + 8*D*(s*k*j+D*j^2) := by
      dsimp [g]
      rw [hv]
      rcases hs with he | he <;> rw [he] <;> ring
    _ = k^2 + 16*D*m := by rw [hm]; ring

private theorem oddResidueDataNat (D k u A B C x y : ℕ)
    (hD : 0 < D) (hk : 0 < k) (hDo : Odd D) (hko : Odd k) (hu : u = D * k)
    (hA : A + 1 = 2 * u ^ 2) (hprime : A.Prime) (hB : 3 ≤ B) (hC : B < C)
    (hBC : B * C = 2 * u ^ 2 + 1) (hx : x ^ 2 = B + A * C) (hy : y ^ 2 = C + A * B)
    (hdx : 2 * D ∣ x) (hdy : 2 * D ∣ y) :
    ∃ g m : ℤ, 0 < g ∧ 4 * (D : ℤ) ^ 2 * g < (k : ℤ) ^ 2 + 16 ∧ g = (k : ℤ) ^ 2 + 16 * D * m := by
  obtain ⟨X, hX⟩ := hdx
  obtain ⟨Y, hY⟩ := hdy
  have hpz : Prime (A : ℤ) := Nat.prime_iff_prime_int.mp hprime
  obtain ⟨a, ha⟩ := hDo
  obtain ⟨b, hb⟩ := hko
  have hod : Odd (D : ℤ) := ⟨(a : ℤ), by exact_mod_cast ha⟩
  have hok : Odd (k : ℤ) := ⟨(b : ℤ), by exact_mod_cast hb⟩
  exact oddResidueData D k u A B C x y X Y (by exact_mod_cast hD) (by exact_mod_cast hk) hod hok
    (by exact_mod_cast hu) (by exact_mod_cast hA) hpz (by exact_mod_cast hB)
    (by exact_mod_cast hC) (by exact_mod_cast hBC) (by exact_mod_cast hx)
    (by exact_mod_cast hy) (by positivity) (by positivity) (by exact_mod_cast hX) (by exact_mod_cast hY)

end A235334Wide

namespace A235334Review

/-- The mod-16D obstruction for positive odd D and k. -/
theorem largerPrimeOfOddResidueGap (D k : ℕ) (hD : 0 < D) (hk : 0 < k) (hDo : Odd D) (hko : Odd k)
    (hinert : ∀ p : ℕ, p.Prime → p ∣ D → p = 2 ∨ p % 4 = 3)
    (hgap : ∀ g m : ℤ, 0 < g → 4 * (D : ℤ) ^ 2 * g < (k : ℤ) ^ 2 + 16 → g = (k : ℤ) ^ 2 + 16 * D * m → False)
    (hap : (2 * (D * k) ^ 2 - 1).Prime)
    (hall : ∀ a b : ℕ, 0 < a → 0 < b →
      a * b = (2 * (D * k) ^ 2 - 1) * (2 * (D * k) ^ 2 + 1) → IsSquare (a + b)) :
    (2 * (D * k) ^ 2 + 1).Prime := by
  let u := D * k
  let A := 2 * u ^ 2 - 1
  let Q := 2 * u ^ 2 + 1
  change A.Prime at hap
  change ∀ a b : ℕ, 0 < a → 0 < b → a * b = A * Q → IsSquare (a + b) at hall
  change Q.Prime
  have hup : 0 < u := Nat.mul_pos hD hk
  have hus : 0 < u ^ 2 := by positivity
  have hA1 : A + 1 = 2 * u ^ 2 := by dsimp [A]; omega
  have hAp := hap.pos
  have hQ2 : 2 ≤ Q := by dsimp [Q]; omega
  have hQp : 0 < Q := by omega
  have hQodd : ¬ 2 ∣ Q := by dsimp [Q]; omega
  have hsf := squarefree (A * Q) (Nat.mul_pos hAp hQp) hall
  by_contra hnp
  let B := Q.minFac
  have hpB : B.Prime := Nat.minFac_prime (by omega : Q ≠ 1)
  have hBmin : B < Q := (Nat.not_prime_iff_minFac_lt hQ2).mp hnp
  have hBdiv : B ∣ Q := Nat.minFac_dvd Q
  obtain ⟨C, hCQ⟩ := hBdiv
  have hBC : B * C = Q := hCQ.symm
  have hCdiv : C ∣ Q := ⟨B, hCQ.trans (Nat.mul_comm B C)⟩
  have hBodd : ¬ 2 ∣ B := fun h => hQodd (h.trans ⟨C, hCQ⟩)
  have hCodd : ¬ 2 ∣ C := fun h => hQodd (h.trans hCdiv)
  have hB3 : 3 ≤ B := by have := hpB.two_le; omega
  have hC2 : 2 ≤ C := by
    by_contra! hn
    have h01 : C = 0 ∨ C = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0, Nat.mul_zero] at hBC
      omega
    · rw [h1, Nat.mul_one] at hBC
      omega
  have hBCle : B ≤ C := Nat.minFac_le_of_dvd hC2 hCdiv
  have hne : B ≠ C := by
    intro he
    apply Nat.squarefree_iff_prime_squarefree.mp hsf B hpB
    refine ⟨A, ?_⟩
    calc
      A * Q = A * (B * C) := by rw [hBC]
      _ = B * B * A := by rw [← he]; ring
  have hlt : B < C := by omega
  have hBp : 0 < B := by omega
  have hCp : 0 < C := by omega
  obtain ⟨x, hx0⟩ := hall B (A * C) hBp (Nat.mul_pos hAp hCp) (by rw [← hBC]; ring)
  obtain ⟨y, hy0⟩ := hall C (A * B) hCp (Nat.mul_pos hAp hBp) (by rw [← hBC]; ring)
  have hx : x ^ 2 = B + A * C := by simpa only [sq] using hx0.symm
  have hy : y ^ 2 = C + A * B := by simpa only [sq] using hy0.symm
  have hsumEven : 2 ∣ B + C := by omega
  obtain ⟨t, ht⟩ := hsumEven
  have hsum : x ^ 2 + y ^ 2 = 4 * D ^ 2 * (k ^ 2 * t) := by
    calc
      x ^ 2 + y ^ 2 = (A + 1) * (B + C) := by rw [hx, hy]; ring
      _ = 4 * D ^ 2 * (k ^ 2 * t) := by rw [hA1, ht]; dsimp [u]; ring
  obtain ⟨hdx, hdy⟩ := inertSquareRoots D hD hinert x y (k ^ 2 * t) hsum
  obtain ⟨g, m, hg, hb, hm⟩ := A235334Wide.oddResidueDataNat D k u A B C x y hD hk hDo hko rfl hA1 hap hB3 hlt hBC hx hy hdx hdy
  exact hgap g m hg hb hm

private theorem oddParameterGap (d e : ℤ) (hd : 3 ≤ d) (he : Odd e) (hbound : e^4 < 2*d^2) :
    let D := d^2
    let k := (2*d*e)^2+1
    ∀ g m : ℤ, 0<g → 4*D^2*g < k^2+16 → g=k^2+16*D*m → False := by
  let D := d^2
  let k := (2*d*e)^2+1
  change ∀ g m : ℤ, 0<g → 4*D^2*g < k^2+16 → g=k^2+16*D*m → False
  intro g m hg hb hm
  change e^4 < 2*D at hbound
  have hD : 9 ≤ D := by
    have h := mul_nonneg (show 0≤d-3 by omega) (show 0≤d+3 by omega)
    dsimp [D]
    nlinarith only [h]
  have hDp : 0 < D := by omega
  have hD2 : 9 ≤ D^2 := by
    have h := mul_nonneg (show 0≤D-3 by omega) (show 0≤D+3 by omega)
    nlinarith only [h]
  have hsmall : e^2 ≤ D := by
    by_contra! hgt
    have h := mul_nonneg (show 0≤e^2-D by omega) (show 0≤e^2+D by positivity)
    have h' := mul_nonneg (show 0≤D-2 by omega) (show 0≤D by omega)
    nlinarith only [h,h',hbound]
  have hk : k=4*D*e^2+1 := by dsimp [k,D]; ring
  have hcap : k^2+16 < 32*D^3 := by
    have h1 := mul_nonneg (show 0≤16*D^2 by positivity) (show 0≤2*D-1-e^4 by omega)
    have h2 := mul_nonneg (show 0≤8*D by positivity) (sub_nonneg.mpr hsmall)
    rw [hk]
    nlinarith only [h1,h2,hD2]
  have hgcap : g < 8*D := by
    by_contra! hge
    have h := mul_nonneg (show 0≤4*D^2 by positivity) (sub_nonneg.mpr hge)
    nlinarith only [h,hb,hcap]
  obtain ⟨a, ha⟩ := he
  let q := D*e^4 + 2*a^2 + 2*a+m
  have heq : g=8*D+1+16*D*q := by rw [hm,hk]; dsimp [q]; rw [ha]; ring
  by_cases hq : 0≤q
  · have h := mul_nonneg (show 0≤16*D by positivity) hq
    linarith only [h,heq,hgcap]
  · have h := mul_nonneg (show 0≤16*D by positivity) (show 0≤ -q-1 by omega)
    nlinarith only [h,heq,hg,hD]

/-- The larger normalized factor is prime in the two-parameter odd family. -/
theorem largerPrimeOfOddUnboundedFamily :
    ∀ d e : ℕ, 3 ≤ d → Odd d → 0 < e → Odd e → e^4 < 2*d^2 →
    (∀ p : ℕ, p.Prime → p ∣ d → p=2 ∨ p%4=3) →
    let D := d^2
    let k := (2*d*e)^2+1
    let u := D*k
    (2*u^2-1).Prime →
    (∀ a b : ℕ, 0<a → 0<b → a*b=(2*u^2-1)*(2*u^2+1) → IsSquare (a+b)) →
    (2*u^2+1).Prime := by
  intro d e hd hod he hoe hbound hinert
  let D := d^2
  let k := (2*d*e)^2+1
  change (2*(D*k)^2-1).Prime → _ → (2*(D*k)^2+1).Prime
  intro hap hall
  have hdp : 0 < d := by omega
  have hDo : Odd D := by
    obtain ⟨a, ha⟩ := hod
    refine ⟨2*a^2+2*a, ?_⟩
    dsimp [D]
    rw [ha]
    ring
  have hko : Odd k := by
    refine ⟨2*(d*e)^2, ?_⟩
    dsimp [k]
    ring
  have hsup : ∀ p : ℕ, p.Prime → p ∣ D → p=2 ∨ p%4=3 := by
    intro p hp hdiv
    change p ∣ d^2 at hdiv
    rw [sq] at hdiv
    exact hinert p hp ((hp.dvd_mul.mp hdiv).elim id id)
  apply largerPrimeOfOddResidueGap D k (by dsimp [D]; positivity) (by dsimp [k]; positivity) hDo hko hsup _ hap hall
  obtain ⟨a, ha⟩ := hoe
  have hoeZ : Odd (e : ℤ) := ⟨(a : ℤ), by exact_mod_cast ha⟩
  simpa only [D, k, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
    (oddParameterGap (d : ℤ) (e : ℤ) (by exact_mod_cast hd) hoeZ (by exact_mod_cast hbound))

/-- Admissible odd parameters have arbitrarily large cofactor ratios. -/
theorem oddCofactorRatiosUnbounded :
    ∀ M : ℕ, ∃ d e : ℕ, 3 ≤ d ∧ Odd d ∧ 0 < e ∧ Odd e ∧ e^4 < 2*d^2 ∧
    (∀ p : ℕ, p.Prime → p ∣ d → p=2 ∨ p%4=3) ∧
    M*d^2 < (2*d*e)^2+1 := by
  intro M
  let e := 3^(M+1)
  let d := e^2
  have hlarge : ∀ n : ℕ, n+3 ≤ 3^(n+1) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ 3 (n+1)]; omega
  have hM : M+3 ≤ e := hlarge M
  have hep : 0 < e := by omega
  have he3 : 3 ≤ e := by omega
  have hd3 : 3 ≤ d := by
    have h := Nat.mul_le_mul he3 he3
    dsimp [d]
    nlinarith only [h]
  have oddpow : ∀ n : ℕ, Odd (3^n : ℕ) := by
    intro n
    induction n with
    | zero => exact ⟨0, by decide⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨3*a+1, ?_⟩
      rw [pow_succ,ha]
      ring
  have hoe : Odd e := oddpow (M+1)
  have hod : Odd d := by
    obtain ⟨a, ha⟩ := hoe
    refine ⟨2*a^2+2*a, ?_⟩
    dsimp [d]
    rw [ha]
    ring
  have hsize : e^4 < 2*d^2 := by
    have h : 0 < e^4 := by positivity
    dsimp [d]
    nlinarith only [h]
  refine ⟨d,e,hd3,hod,hep,hoe,hsize,?_,?_⟩
  · intro p hp hdiv
    right
    change p ∣ e^2 at hdiv
    rw [sq] at hdiv
    have pe : p ∣ e := (hp.dvd_mul.mp hdiv).elim id id
    have onlyThree : ∀ n : ℕ, p ∣ 3^n → p=3 := by
      intro n
      induction n with
      | zero =>
        intro h
        have hle := Nat.le_of_dvd (by decide : 0<1) (show p ∣ 1 by simpa using h)
        have htwo := hp.two_le
        omega
      | succ n ih =>
        rw [pow_succ]
        intro h
        rcases hp.dvd_mul.mp h with h | h
        · exact ih h
        · exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h).resolve_left hp.ne_one
    have hp3 := onlyThree (M+1) pe
    rw [hp3]
  · have hdp : 0 < d := by omega
    have hscale : M < 4*e^2 := by
      have h := Nat.mul_le_mul_left e (show 1≤e by omega)
      nlinarith only [h,hM,he3]
    calc
      M*d^2 < (4*e^2)*d^2 := Nat.mul_lt_mul_of_pos_right hscale (by positivity)
      _ = (2*d*e)^2 := by ring
      _ < (2*d*e)^2+1 := by omega

end A235334Review

#check (_root_.A235334Review.oddCofactorRatiosUnbounded :
  ∀ M : ℕ, ∃ d e : ℕ, 3 ≤ d ∧ Odd d ∧ 0 < e ∧ Odd e ∧ e^4 < 2*d^2 ∧
    (∀ p : ℕ, p.Prime → p ∣ d → p=2 ∨ p%4=3) ∧
    M*d^2 < (2*d*e)^2+1)
#print axioms _root_.A235334Review.oddCofactorRatiosUnbounded

#check (_root_.A235334Review.largerPrimeOfOddUnboundedFamily :
  ∀ d e : ℕ, 3 ≤ d → Odd d → 0 < e → Odd e → e^4 < 2*d^2 →
    (∀ p : ℕ, p.Prime → p ∣ d → p=2 ∨ p%4=3) →
    let D := d^2
    let k := (2*d*e)^2+1
    let u := D*k
    (2*u^2-1).Prime →
    (∀ a b : ℕ, 0<a → 0<b → a*b=(2*u^2-1)*(2*u^2+1) → IsSquare (a+b)) →
    (2*u^2+1).Prime)
#print axioms _root_.A235334Review.largerPrimeOfOddUnboundedFamily
