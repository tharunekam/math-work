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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem singleton_box :
    ∀ i : Fin 25, ∀ j : Fin 17, ∀ h : Fin 51,
      let c : ℤ := (i.val : ℤ)-12
      let k : ℤ := (j.val : ℤ)-8
      let l : ℤ := (h.val : ℤ)-25
      let b := 2*c+k
      let a := 5*c+b+l
      norm ⟨a,b,c⟩ = 1 → (⟨a,b,c⟩ : Cubic) = 1 := by
  decide +kernel

private theorem bounded_box {a b c : ℤ} (hn : norm ⟨a,b,c⟩ = 1)
    (hc : |c| ≤ 12) (hk : |b-2*c| ≤ 8) (hl : |a-5*c-b| ≤ 25) :
    (⟨a,b,c⟩ : Cubic)=1 := by
  rw [abs_le] at hc hk hl
  let i : Fin 25 := ⟨(c+12).toNat, by omega⟩
  let j : Fin 17 := ⟨(b-2*c+8).toNat, by omega⟩
  let h : Fin 51 := ⟨(a-5*c-b+25).toNat, by omega⟩
  have hi : (i.val:ℤ)-12=c := by dsimp [i]; omega
  have hj : (j.val:ℤ)-8=b-2*c := by dsimp [j]; omega
  have hh : (h.val:ℤ)-25=a-5*c-b := by dsimp [h]; omega
  have r := singleton_box i j h
  dsimp only at r
  rw [hi, hj, hh] at r
  rw [show 2*c+(b-2*c)=b by ring, show 5*c+b+(a-5*c-b)=a by ring] at r
  exact r hn

private theorem sub_bound (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le x (-y))

private theorem reduced_window (t : ℝ) (ht : t^3+3*t=18) (ht0 : 2 ≤ t)
    (ht1 : t ≤ 9/4) (z : Cubic) (hn : norm z = 1)
    (lo : 1/150 ≤ value t z) (hi : value t z ≤ 150) : z = 1 := by
  obtain ⟨A,B,C⟩ := z
  let a : ℝ := A
  let b : ℝ := B
  let c : ℝ := C
  let R := a+b*t+c*t^2
  let X := (2*a-b*t-c*(t^2+6))/2
  let T := b-c*t
  change 1/150 ≤ R at lo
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
      arch_identity a b c t ht, hn']
    norm_num
  have ht2 : 4 ≤ t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht0) (by linarith : 0 ≤ t+2)]
  have ht2' : t^2 ≤ (9/4:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (by linarith : 0 ≤ 9/4+t)]
  have hQ : 0 ≤ 4*X^2+(3*t^2+12)*T^2 := by positivity
  have hQ' : 4*X^2+(3*t^2+12)*T^2 ≤ 600 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) hQ]
  have hXT : 4*X^2+24*T^2 ≤ 600 := by
    nlinarith [mul_nonneg (show 0 ≤ 3*t^2-12 by linarith) (sq_nonneg T)]
  have hX : |X| ≤ 13 := by
    nlinarith [sq_abs X, abs_nonneg X, sq_nonneg T,
      mul_self_nonneg (|X|-13)]
  have hT : |T| ≤ 5 := by
    by_contra! hh
    have := mul_pos (sub_pos.mpr hh) (show 0 < |T|+5 by positivity)
    nlinarith [sq_abs T, sq_nonneg X]
  have htA : |t| ≤ 9/4 := by rw [abs_of_nonneg (by linarith)]; exact ht1
  have hRA : |R| ≤ 150 := by rw [abs_of_nonneg (by linarith)]; exact hi
  have hCeq : (6*c)*(t^2+1)=2*R-2*X-3*t*T := by dsimp [R,X,T]; ring
  have hCprod : |(6*c)*(t^2+1)| ≤ 2*150+2*13+3*(9/4:ℝ)*5 := by
    rw [hCeq]
    calc
      _ ≤ |2*R-2*X|+|3*t*T| := sub_bound _ _
      _ ≤ (|2*R|+|2*X|)+|3*t*T| := by gcongr; exact sub_bound _ _
      _ ≤ _ := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),
          abs_of_nonneg (by norm_num : 0 ≤ (3:ℝ))]
        gcongr
  have hC : |c| ≤ 12 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ t^2+1 by positivity)] at hCprod
    norm_num at hCprod
    nlinarith [mul_nonneg (abs_nonneg c) (sub_nonneg.mpr ht2)]
  have htd : |t-2| ≤ 1/4 := by rw [abs_of_nonneg (by linarith)]; linarith
  have htd2 : |t^2-4| ≤ 17/16 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hK : |b-2*c| ≤ 8 := by
    rw [show b-2*c=T+c*(t-2) by dsimp [T]; ring]
    calc
      _ ≤ |T|+|c*(t-2)| := abs_add_le _ _
      _ ≤ 5+12*(1/4:ℝ) := by rw [abs_mul]; gcongr
      _ = 8 := by norm_num
  have hB : |b| ≤ 32 := by
    calc
      _ = |2*c+(b-2*c)| := by ring_nf
      _ ≤ |2*c|+|b-2*c| := abs_add_le _ _
      _ ≤ 2*12+8 := by rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]; gcongr
      _ = _ := by norm_num
  have hLeq : 2*(a-5*c-b)=2*X+(t-2)*b+(t^2-4)*c := by dsimp [X]; ring
  have hL : |a-5*c-b| ≤ 25 := by
    have hprod : |2*(a-5*c-b)| ≤ 2*13+(1/4:ℝ)*32+(17/16:ℝ)*12 := by
      rw [hLeq]
      calc
        _ ≤ |2*X+(t-2)*b|+|(t^2-4)*c| := abs_add_le _ _
        _ ≤ (|2*X|+|(t-2)*b|)+|(t^2-4)*c| := by gcongr; exact abs_add_le _ _
        _ ≤ _ := by simp only [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]; gcongr
    rw [abs_mul] at hprod
    norm_num at hprod
    linarith
  dsimp only [a,b,c] at hC hK hL
  apply bounded_box hn
  · exact_mod_cast hC
  · exact_mod_cast hK
  · exact_mod_cast hL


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
