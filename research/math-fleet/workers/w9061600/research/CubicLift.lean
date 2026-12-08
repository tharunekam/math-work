import CubicOrder

namespace Mordell82.Cubic

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def addTr (x y : Cubic) : Cubic :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩

private def scaleTr (m : ℤ) (x : Cubic) : Cubic :=
  ⟨m*x.a, m*x.b, m*x.c⟩

private def perturb (q : ℤ) (x : Cubic) : Cubic :=
  ⟨1+q*x.a, q*x.b, q*x.c⟩

private def triangular : ℕ → ℤ
  | 0 => 0
  | n+1 => triangular n + n

/-- Integral Taylor expansion about the identity through the quadratic term. -/
private theorem expansion (q : ℤ) (x : Cubic) (n : ℕ) :
    ∃ w : Cubic, (perturb q x)^n =
      perturb q (addTr (scaleTr n x)
        (addTr (scaleTr (q*triangular n) (x*x)) (scaleTr (q^2) w))) := by
  induction n with
  | zero =>
    refine ⟨⟨0,0,0⟩, ?_⟩
    apply Cubic.ext <;> simp [perturb, addTr, scaleTr, triangular]
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨addTr w (addTr (scaleTr (triangular n) ((x*x)*x)) (scaleTr q (w*x))), ?_⟩
    rw [pow_succ, hw]
    apply Cubic.ext <;>
      simp only [perturb, addTr, scaleTr, triangular, Nat.cast_succ, mul_a, mul_b, mul_c] <;> ring

private theorem lift_twenty_nine (s : ℤ) (x : Cubic) (hx : ¬ (29 : ℤ) ∣ x.c) :
    ∃ y : Cubic, (perturb (29*s) x)^29 = perturb (29*(29*s)) y ∧ ¬ (29 : ℤ) ∣ y.c := by
  obtain ⟨w, hw⟩ := expansion (29*s) x 29
  let z := addTr (scaleTr (14*s) (x*x)) (scaleTr (s^2) w)
  refine ⟨addTr x (scaleTr 29 z), ?_, ?_⟩
  · rw [hw]
    have val : triangular 29 = 406 := by decide
    apply Cubic.ext <;>
      simp only [val, perturb, addTr, scaleTr, z, Nat.cast_ofNat] <;> ring
  · rintro ⟨j, hj⟩
    apply hx
    refine ⟨j-z.c, ?_⟩
    change x.c + 29*z.c = 29*j at hj
    linarith

/-- A nonzero first digit in the t² coordinate survives all positive powers,
after removing the exact power of 29 in the exponent. -/
private theorem positive_power (n : ℕ) :
    ∀ (s : ℤ), s ≠ 0 → ∀ x : Cubic, (¬ (29 : ℤ) ∣ x.c) →
      ((perturb (29*s) x)^n).c = 0 → n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs x hx hz
    by_cases hzero : n = 0
    · exact hzero
    by_cases hd : 29 ∣ n
    · obtain ⟨t, ht⟩ := hd
      have hlt : t < n := by omega
      obtain ⟨y, hp, hy⟩ := lift_twenty_nine s x hx
      have hyt : ((perturb (29*(29*s)) y)^t).c = 0 := by
        rw [← hp, ← pow_mul, ← ht]
        exact hz
      have et := ih t hlt (29*s) (mul_ne_zero (by decide) hs) y hy hyt
      omega
    · obtain ⟨w, hw⟩ := expansion (29*s) x n
      rw [hw] at hz
      change (29*s)*((n : ℤ)*x.c + ((29*s*triangular n)*(x*x).c + (29*s)^2*w.c)) = 0 at hz
      have he := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by decide) hs)
      have hm : (29 : ℤ) ∣ (n : ℤ)*x.c := by
        refine ⟨-(s*triangular n*(x*x).c + 29*s^2*w.c), ?_⟩
        linear_combination he
      have prime : Prime (29 : ℤ) := by norm_num
      have nn : (29 : ℤ) ∣ (n : ℤ) := (prime.dvd_mul.mp hm).resolve_right hx
      exact False.elim (hd (by exact_mod_cast nn))

private theorem nonzero_coordinate (g x : Cubic)
    (hg : g^24 = perturb 29 x) (hx : ¬ (29 : ℤ) ∣ x.c)
    (period : ∀ i : Fin 24, (29 : ℤ) ∣ (g^i.val).c → i.val = 0)
    (n : ℕ) (hn : (g^n).c = 0) : n = 0 := by
  have split : g^n = g^(n%24) * (perturb 29 x)^(n/24) := by
    rw [← hg, ← pow_mul, ← pow_add, Nat.mod_add_div]
  obtain ⟨w, hw⟩ := expansion 29 x (n/24)
  let y := addTr (scaleTr ((n/24 : ℕ) : ℤ) x)
    (addTr (scaleTr (29*triangular (n/24)) (x*x)) (scaleTr (29^2) w))
  have hpow : (perturb 29 x)^(n/24) = perturb 29 y := hw
  let z := g^(n%24)
  have h : (z * perturb 29 y).c = 0 := by
    change (g^(n%24) * perturb 29 y).c = 0
    rwa [← hpow, ← split]
  have hm : (29 : ℤ) ∣ z.c := by
    refine ⟨-(z.a*y.c + z.b*y.b + z.c*y.a - 3*z.c*y.c), ?_⟩
    change z.a*(29*y.c) + z.b*(29*y.b) + z.c*(1+29*y.a) - 3*z.c*(29*y.c) = 0 at h
    linear_combination h
  have hr := period ⟨n%24,Nat.mod_lt _ (by decide)⟩ hm
  change n%24 = 0 at hr
  rw [split, hr, pow_zero, one_mul] at hn
  have hm0 := positive_power (n/24) 1 (by decide) x hx (by simpa using hn)
  omega

private def firstDigit (g : Cubic) : Cubic :=
  ⟨((g^24).a - 1)/29, (g^24).b/29, (g^24).c/29⟩

theorem unitSmall_zero_quadratic_exponent (n : ℕ) (h : (unitSmall^n).c = 0) : n = 0 :=
  nonzero_coordinate unitSmall (firstDigit unitSmall) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n h

theorem unitLarge_zero_quadratic_exponent (n : ℕ) (h : (unitLarge^n).c = 0) : n = 0 :=
  nonzero_coordinate unitLarge (firstDigit unitLarge) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n h

end Mordell82.Cubic

#print axioms Mordell82.Cubic.unitSmall_zero_quadratic_exponent
#print axioms Mordell82.Cubic.unitLarge_zero_quadratic_exponent
