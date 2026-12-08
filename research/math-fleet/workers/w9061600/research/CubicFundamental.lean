import CubicOrder

/-! Fundamental positive norm-one unit in the order Z[t] for t³+3t=18. -/

namespace Mordell82.Cubic

private def value (t : ℝ) (z : Cubic) : ℝ :=
  (z.a : ℝ) + (z.b : ℝ)*t + (z.c : ℝ)*t^2

private theorem value_mul (t : ℝ) (ht : t^3 + 3*t = 18) (z w : Cubic) :
    value t (z*w) = value t z * value t w := by
  simp only [value, mul_a, mul_b, mul_c]
  push_cast
  linear_combination -((z.c:ℝ)*w.c*t + (z.b:ℝ)*w.c + (z.c:ℝ)*w.b) * ht

private theorem value_one (t : ℝ) : value t 1 = 1 := by simp [value]

private theorem value_pow (t : ℝ) (ht : t^3 + 3*t = 18) (z : Cubic) (n : ℕ) :
    value t (z^n) = (value t z)^n := by
  induction n with
  | zero => simp [value_one]
  | succ n ih => rw [pow_succ, value_mul t ht, ih, pow_succ]

private theorem norm_pow_eq_one {z : Cubic} (h : norm z = 1) (n : ℕ) :
    norm (z^n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, norm_mul, ih, h, one_mul]

private theorem arch_identity (a b c t : ℝ) (ht : t^3+3*t=18) :
    (a+b*t+c*t^2)*((2*a-b*t-c*(t^2+6))^2 +
      (3*t^2+12)*(b-c*t)^2) =
    4*(a^3-6*a^2*c+3*a*b^2-54*a*b*c+9*a*c^2+18*b^3+54*b*c^2+324*c^3) := by
  linear_combination (4*c^3*t^3+12*c^3*t-12*a*b*c+4*b^3+12*b*c^2+72*c^3)*ht

/-- On the upper half of the reduced window, only 81 integral triples remain. -/
private theorem singleton_upper_box :
    ∀ i : Fin 9, ∀ j : Fin 3, ∀ h : Fin 3,
      let c : ℤ := i.val
      let b : ℤ := 2*c+(j.val : ℤ)
      let a : ℤ := 8*c+(h.val : ℤ)-1
      norm ⟨a,b,c⟩ = 1 → (⟨a,b,c⟩ : Cubic) = 1 := by
  decide +kernel

private theorem upper_box {a b c : ℤ} (hn : norm ⟨a,b,c⟩ = 1)
    (hc0 : 0 ≤ c) (hc8 : c ≤ 8) (hk0 : 0 ≤ b-2*c) (hk2 : b-2*c ≤ 2)
    (hl0 : -1 ≤ a-8*c) (hl1 : a-8*c ≤ 1) : (⟨a,b,c⟩ : Cubic) = 1 := by
  let i : Fin 9 := ⟨c.toNat, by omega⟩
  let j : Fin 3 := ⟨(b-2*c).toNat, by omega⟩
  let h : Fin 3 := ⟨(a-8*c+1).toNat, by omega⟩
  have hi : (i.val : ℤ) = c := by dsimp [i]; omega
  have hj : (j.val : ℤ) = b-2*c := by dsimp [j]; omega
  have hh : (h.val : ℤ) = a-8*c+1 := by dsimp [h]; omega
  have test := singleton_upper_box i j h
  dsimp only at test
  rw [hi, hj, hh, show 2*c+(b-2*c)=b by ring,
    show 8*c+(a-8*c+1)-1=a by ring] at test
  exact test hn

private def adjugate (z : Cubic) : Cubic :=
  ⟨(z.a-3*z.c)^2-18*z.b*z.c+3*z.b^2,
   -z.a*z.b+18*z.c^2, z.b^2-z.a*z.c+3*z.c^2⟩

private theorem mul_adjugate {z : Cubic} (hn : norm z = 1) : z*adjugate z = 1 := by
  apply Cubic.ext
  · rw [mul_a, one_a, ← hn]
    simp only [adjugate,norm]
    ring
  · simp only [mul_b, one_b, adjugate]
    ring
  · simp only [mul_c, one_c, adjugate]
    ring

private theorem upper_reduced_window (t : ℝ) (ht : t^3+3*t=18) (ht0 : 2 ≤ t)
    (ht1 : t ≤ 9/4) (z : Cubic) (hn : norm z = 1)
    (lo : 1 ≤ value t z) (hi : value t z ≤ 150) : z = 1 := by
  obtain ⟨A,B,C⟩ := z
  let a : ℝ := A
  let b : ℝ := B
  let c : ℝ := C
  let R := a+b*t+c*t^2
  let X := (2*a-b*t-c*(t^2+6))/2
  let T := b-c*t
  change 1 ≤ R at lo
  change R ≤ 150 at hi
  have hn' : a^3-6*a^2*c+3*a*b^2-54*a*b*c+9*a*c^2+
      18*b^3+54*b*c^2+324*c^3=1 := by
    dsimp [a,b,c]
    have hh := hn
    dsimp only [norm] at hh
    exact_mod_cast hh
  have hid : R*(4*X^2+(3*t^2+12)*T^2)=4 := by
    dsimp [R,X,T]
    rw [show 4*((2*a-b*t-c*(t^2+6))/2)^2=(2*a-b*t-c*(t^2+6))^2 by ring,
      arch_identity a b c t ht, hn'] <;> norm_num
  have ht2 : 5 ≤ t^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ t^2+3 by positivity)]
  have ht2' : t^2 ≤ (9/4:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ 9/4+t by linarith)]
  have hQ : 0 ≤ 4*X^2+(3*t^2+12)*T^2 := by positivity
  have hQ' : 4*X^2+(3*t^2+12)*T^2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) hQ]
  have hXT : 4*X^2+27*T^2 ≤ 4 := by
    nlinarith [mul_nonneg (show 0 ≤ 3*t^2-15 by linarith) (sq_nonneg T)]
  have hX : |X| ≤ 1 := by
    by_contra! bad
    have pos := mul_pos (sub_pos.mpr bad) (show 0 < |X|+1 by positivity)
    nlinarith [sq_abs X, sq_nonneg T]
  have hT : |T| ≤ 2/5 := by
    by_contra! bad
    have pos := mul_pos (sub_pos.mpr bad) (show 0 < |T|+2/5 by positivity)
    nlinarith [sq_abs T, sq_nonneg X]
  obtain ⟨hXm,hXp⟩ := abs_le.mp hX
  obtain ⟨hTm,hTp⟩ := abs_le.mp hT
  have htp : |t*T| ≤ 9/10 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ t by linarith)]
    calc
      t*|T| ≤ (9/4:ℝ)*(2/5) := mul_le_mul ht1 hT (abs_nonneg T) (by norm_num)
      _ = _ := by norm_num
  obtain ⟨htm,htp'⟩ := abs_le.mp htp
  have hCeq : (6*c)*(t^2+1)=2*R-2*X-3*(t*T) := by dsimp [R,X,T]; ring
  have hcneg : -1 < c := by
    by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ -1-c by linarith) (show 0 ≤ t^2+1 by positivity)]
  have hcup : c < 9 := by
    by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ c-9 by linarith) (show 0 ≤ t^2+1 by positivity)]
  dsimp only [c] at hcneg hcup
  have hci0 : (-1:ℤ) < C := by exact_mod_cast hcneg
  have hci1 : C < (9:ℤ) := by exact_mod_cast hcup
  have ci0 : 0 ≤ C := by omega
  have ci8 : C ≤ 8 := by omega
  have cr0 : 0 ≤ c := by
    change (0:ℝ) ≤ (C:ℝ)
    exact_mod_cast ci0
  have cr8 : c ≤ 8 := by
    change (C:ℝ) ≤ 8
    exact_mod_cast ci8
  have hkt : c*(t-2) ≤ 2 := by
    calc
      _ ≤ 8*(1/4:ℝ) := mul_le_mul cr8 (by linarith) (by linarith) (by norm_num)
      _ = _ := by norm_num
  have hkt0 : 0 ≤ c*(t-2) := mul_nonneg cr0 (sub_nonneg.mpr ht0)
  have hkeq : b-2*c=T+c*(t-2) := by dsimp [T]; ring
  have klow : -1 < b-2*c := by linarith
  have khigh : b-2*c < 3 := by linarith
  dsimp only [b,c] at klow khigh
  have ki0 : (-1:ℤ) < B-2*C := by exact_mod_cast klow
  have ki2 : B-2*C < (3:ℤ) := by exact_mod_cast khigh
  have hlt : c*(t^2-5) ≤ 1/2 := by
    calc
      _ ≤ 8*(1/16:ℝ) := mul_le_mul cr8 (by linarith) (sub_nonneg.mpr ht2) (by norm_num)
      _ = _ := by norm_num
  have hlt0 : 0 ≤ c*(t^2-5) := mul_nonneg cr0 (sub_nonneg.mpr ht2)
  have hleq : 2*(a-8*c)=2*X+2*(c*(t^2-5))+t*T := by dsimp [X,T]; ring
  have llow : -2 < a-8*c := by linarith
  have lhigh : a-8*c < 2 := by linarith
  dsimp only [a,c] at llow lhigh
  have li0 : (-2:ℤ) < A-8*C := by exact_mod_cast llow
  have li1 : A-8*C < (2:ℤ) := by exact_mod_cast lhigh
  exact upper_box hn ci0 ci8 (by omega) (by omega) (by omega) (by omega)

private theorem reduced_window (t : ℝ) (ht : t^3+3*t=18) (ht0 : 2 ≤ t)
    (ht1 : t ≤ 9/4) (z : Cubic) (hn : norm z = 1)
    (lo : 1/150 ≤ value t z) (hi : value t z ≤ 150) : z = 1 := by
  by_cases large : 1 ≤ value t z
  · exact upper_reduced_window t ht ht0 ht1 z hn large hi
  have hinv := mul_adjugate hn
  have hnorm : norm (adjugate z) = 1 := by
    have h := congrArg norm hinv
    simpa only [norm_mul, hn, one_mul, norm_one] using h
  have hr : value t z * value t (adjugate z) = 1 := by
    rw [← value_mul t ht, hinv, value_one]
  have hz : 0 < value t z := by linarith
  have hadj0 : 0 < value t (adjugate z) := by
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos hz.le bad
    linarith
  have low' : 1 ≤ value t (adjugate z) := by
    nlinarith [mul_nonneg (show 0 ≤ 1-value t z by linarith) hadj0.le]
  have high' : value t (adjugate z) ≤ 150 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) hadj0.le]
  have ha := upper_reduced_window t ht ht0 ht1 (adjugate z) hnorm low' high'
  simpa only [ha,mul_one] using hinv

private theorem norm_pos_under_embedding (t : ℝ) (ht : t^3+3*t=18)
    (z : Cubic) (hz : norm z = 1) : 0 < value t z := by
  obtain ⟨a,b,c⟩ := z
  have hnorm := hz
  dsimp only [norm] at hnorm
  have hr : (a:ℝ)^3-6*(a:ℝ)^2*c+3*(a:ℝ)*b^2-54*(a:ℝ)*b*c+
      9*(a:ℝ)*c^2+18*(b:ℝ)^3+54*(b:ℝ)*c^2+324*(c:ℝ)^3=1 := by
    exact_mod_cast hnorm
  have hh := arch_identity (a:ℝ) (b:ℝ) (c:ℝ) t ht
  rw [hr] at hh
  have hprod : 0 < ((a:ℝ)+b*t+c*t^2) *
      ((2*(a:ℝ)-b*t-c*(t^2+6))^2+(3*t^2+12)*((b:ℝ)-c*t)^2) := by linarith
  exact pos_of_mul_pos_left hprod (by positivity)

private theorem undo (u v z : Cubic) (n : ℕ) (huv : u*v=1)
    (h : z*u^n=1) : z=v^n := by
  calc
    z = z*(u*v)^n := by rw [huv, one_pow, mul_one]
    _ = (z*u^n)*v^n := by rw [mul_pow, mul_assoc]
    _ = v^n := by rw [h, one_mul]

/-- Every norm-one element is a nonnegative power of one of the two reciprocal units. -/
theorem norm_one_unit_powers (z : Cubic) (hz : norm z = 1) :
    ∃ n : ℕ, z = unitSmall^n ∨ z = unitLarge^n := by
  obtain ⟨t, ⟨ht0,ht1⟩, ht⟩ :=
    intermediate_value_Icc (f:=fun x : ℝ => x^3+3*x)
      (show (2:ℝ) ≤ 9/4 by norm_num) (by fun_prop)
      (show (18:ℝ) ∈ Set.Icc ((2:ℝ)^3+3*2) ((9/4:ℝ)^3+3*(9/4)) by
        constructor <;> norm_num)
  change t^3+3*t=18 at ht
  let r := value t z
  let u := value t unitSmall
  let v := value t unitLarge
  have hr : 0<r := norm_pos_under_embedding t ht z hz
  have hu : 0<u := norm_pos_under_embedding t ht unitSmall unitSmall_norm
  have huv : u*v=1 := by
    change value t unitSmall * value t unitLarge = 1
    rw [← value_mul t ht, units_inverse, value_one]
  have hvt : v=9577+2675*t+1193*t^2 := by norm_num [v,value,unitLarge]
  have hv : 1<v := by rw [hvt]; nlinarith [sq_nonneg t]
  have hvmax : v≤22500 := by
    rw [hvt]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ 9/4+t by linarith)]
  have hu1 : u<1 := by nlinarith [mul_pos hu (sub_pos.mpr hv)]
  have hp (n:ℕ) : u^n*v^n=1 := by rw [← mul_pow, huv, one_pow]
  by_cases h : 1 ≤ 150*r
  · obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near h hv
    have hn0 : 0 ≤ u^n := (pow_pos hu _).le
    have h1 := mul_le_mul_of_nonneg_right hn hn0
    have h2 := mul_le_mul_of_nonneg_right hn'.le hn0
    rw [pow_succ] at h2
    have hlo : 1/150 ≤ r*u^n := by nlinarith [hp n]
    have hhi : r*u^n ≤ 150 := by nlinarith [congrArg (fun x:ℝ => x*v) (hp n)]
    have hw := reduced_window t ht ht0 ht1 (z*unitSmall^n)
      (by rw [norm_mul,hz,norm_pow_eq_one unitSmall_norm,one_mul])
    have he : value t (z*unitSmall^n)=r*u^n := by rw [value_mul t ht,value_pow t ht]
    exact ⟨n, Or.inr (undo unitSmall unitLarge z n units_inverse
      (hw (by rw [he]; exact hlo) (by rw [he]; exact hhi)))⟩
  · obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one
      (show 0 < 150*r by positivity) (le_of_not_ge h) hu hu1
    let m:=n+1
    have h1 := mul_le_mul_of_nonneg_right hn.le (pow_pos (lt_trans zero_lt_one hv) m).le
    have h2 := mul_le_mul_of_nonneg_right hn' (pow_pos (lt_trans zero_lt_one hv) m).le
    have h0 : u^(n+1)*v^m=1 := hp m
    have h3 : u^n*v^m=v := by
      dsimp [m]
      rw [pow_succ v, ← mul_assoc, hp n, one_mul]
    have hlo : 1/150 ≤ r*v^m := by nlinarith [h0]
    have hhi : r*v^m ≤ 150 := by nlinarith [h3]
    have hw := reduced_window t ht ht0 ht1 (z*unitLarge^m)
      (by rw [norm_mul,hz,norm_pow_eq_one unitLarge_norm,one_mul])
    have he : value t (z*unitLarge^m)=r*v^m := by rw [value_mul t ht,value_pow t ht]
    exact ⟨m, Or.inl (undo unitLarge unitSmall z m ((mul_comm _ _).trans units_inverse)
      (hw (by rw [he]; exact hlo) (by rw [he]; exact hhi)))⟩

#print axioms norm_one_unit_powers

end Mordell82.Cubic
