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

/-- Coordinatewise reduction keeps every closed computation within one
multiplication of a reduced triple by the fixed unit. -/
private def Agree (x y : Cubic) : Prop :=
  Int.ModEq 841 x.a y.a ∧ Int.ModEq 841 x.b y.b ∧ Int.ModEq 841 x.c y.c

private instance (x y : Cubic) : Decidable (Agree x y) := by
  unfold Agree
  infer_instance

private theorem agree_trans {x y z : Cubic} (h : Agree x y) (k : Agree y z) : Agree x z :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩

private theorem agree_mul_right (g : Cubic) {x y : Cubic} (h : Agree x y) :
    Agree (x*g) (y*g) := by
  obtain ⟨a,b,c⟩ := h
  have bc := (Int.ModEq.mul_right g.c b).add (Int.ModEq.mul_right g.b c)
  refine ⟨?_, ?_, ?_⟩
  · exact (Int.ModEq.mul_right g.a a).add (Int.ModEq.mul_left 18 bc)
  · exact (((Int.ModEq.mul_right g.b a).add (Int.ModEq.mul_right g.a b)).sub
      (Int.ModEq.mul_left 3 bc)).add (Int.ModEq.mul_right g.c (Int.ModEq.mul_left 18 c))
  · exact (((Int.ModEq.mul_right g.c a).add (Int.ModEq.mul_right g.b b)).add
      (Int.ModEq.mul_right g.a c)).sub (Int.ModEq.mul_right g.c (Int.ModEq.mul_left 3 c))

private theorem chain_agrees (g : Cubic) (T : ℕ → Cubic) (base : Agree 1 (T 0))
    (step : ∀ i : Fin 24, Agree (T i.val*g) (T (i.val+1))) (n : ℕ) (hn : n ≤ 24) :
    Agree (g^n) (T n) := by
  induction n with
  | zero => simpa only [pow_zero] using base
  | succ n ih =>
    rw [pow_succ]
    exact agree_trans (agree_mul_right g (ih (by omega))) (step ⟨n,by omega⟩)

private theorem table_separates (g : Cubic) (T : ℕ → Cubic)
    (base : Agree 1 (T 0)) (step : ∀ i : Fin 24, Agree (T i.val*g) (T (i.val+1)))
    (period : ∀ i : Fin 24, (29 : ℤ) ∣ (T i.val).c → i.val = 0)
    (terminal : (T 24).a % 29 = 1 ∧ (T 24).b % 29 = 0 ∧ (T 24).c % 29 = 0 ∧
      ¬ (29 : ℤ) ∣ (T 24).c / 29)
    (n : ℕ) (h : (g^n).c = 0) : n = 0 := by
  obtain ⟨a,b,c⟩ := chain_agrees g T base step 24 (by decide)
  change (g^24).a % 841 = (T 24).a % 841 at a
  change (g^24).b % 841 = (T 24).b % 841 at b
  change (g^24).c % 841 = (T 24).c % 841 at c
  obtain ⟨ta,tb,tc,tf⟩ := terminal
  refine nonzero_coordinate g (firstDigit g) ?_ ?_ ?_ n h
  · apply Cubic.ext
    · change (g^24).a = 1+29*(((g^24).a-1)/29)
      omega
    · change (g^24).b = 29*((g^24).b/29)
      omega
    · change (g^24).c = 29*((g^24).c/29)
      omega
  · change ¬ (29 : ℤ) ∣ (g^24).c/29
    omega
  · intro i hi
    have co := (chain_agrees g T base step i.val (by omega)).2.2
    change (g^i.val).c % 841 = (T i.val).c % 841 at co
    apply period i
    omega

private def unitSmallTable (n : ℕ) : Cubic :=
  (#[⟨1,0,0⟩,
    ⟨770,7,11⟩,
    ⟨244,722,647⟩,
    ⟨268,771,161⟩,
    ⟨13,649,11⟩,
    ⟨292,140,178⟩,
    ⟨822,488,818⟩,
    ⟨42,550,553⟩,
    ⟨668,607,624⟩,
    ⟨2,695,525⟩,
    ⟨96,475,747⟩,
    ⟨541,232,701⟩,
    ⟨818,293,269⟩,
    ⟨190,160,734⟩,
    ⟨503,232,41⟩,
    ⟨251,106,370⟩,
    ⟨168,717,345⟩,
    ⟨262,288,422⟩,
    ⟨766,321,537⟩,
    ⟨303,588,239⟩,
    ⟨557,92,254⟩,
    ⟨581,603,539⟩,
    ⟨564,595,811⟩,
    ⟨819,674,33⟩,
    ⟨407,348,203⟩] : Array Cubic).getD n 1

theorem unitSmall_zero_quadratic_exponent (n : ℕ) (h : (unitSmall^n).c = 0) : n = 0 :=
  table_separates unitSmall unitSmallTable (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n h

private def unitLargeTable (n : ℕ) : Cubic :=
  (#[⟨1,0,0⟩,
    ⟨326,152,352⟩,
    ⟨564,44,318⟩,
    ⟨552,81,829⟩,
    ⟨151,469,80⟩,
    ⟨158,443,442⟩,
    ⟨592,292,450⟩,
    ⟨291,665,799⟩,
    ⟨168,601,374⟩,
    ⟨599,483,254⟩,
    ⟨329,754,447⟩,
    ⟨248,218,821⟩,
    ⟨383,641,472⟩,
    ⟨193,754,382⟩,
    ⟨96,185,399⟩,
    ⟨31,376,235⟩,
    ⟨233,230,798⟩,
    ⟨187,695,350⟩,
    ⟨155,517,64⟩,
    ⟨263,604,642⟩,
    ⟨13,765,823⟩,
    ⟨761,394,277⟩,
    ⟨418,200,241⟩,
    ⟨712,790,765⟩,
    ⟨436,493,638⟩] : Array Cubic).getD n 1

theorem unitLarge_zero_quadratic_exponent (n : ℕ) (h : (unitLarge^n).c = 0) : n = 0 :=
  table_separates unitLarge unitLargeTable (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) n h

end Mordell82.Cubic

#print axioms Mordell82.Cubic.unitSmall_zero_quadratic_exponent
#print axioms Mordell82.Cubic.unitLarge_zero_quadratic_exponent
