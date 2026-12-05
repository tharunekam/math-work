import W96PeakWindowEnergy

/-! # Centered finite Sidon windows before a dense terminal prefix

Cilleruelo, Gaps in Dense Sidon Sets (2000), Lemmas 2.1–2.2 provide the
short-window variance identity. This module transports the centered variance
to ordinary prefix counts with the exact discrete Hardy weights. -/

namespace W96PeakCentered

open Finset W96PeakWindowEnergy W96PeakHardyWindow

def remainder (S : Finset ℕ) (h T : ℕ) : ℝ :=
  (T:ℝ)^2*((h*S.card+2*h.choose 2:ℕ):ℝ) - (T:ℝ)*((h:ℝ)*S.card)^2

def centered (S : Finset ℕ) (h T i : ℕ) : ℝ :=
  (T:ℝ)*cumulative S h i - (i:ℝ)*((h:ℝ)*S.card)

/-- Summing windows through the last complete translate counts every mark h times. -/
theorem complete_mass {S : Finset ℕ} {Y : ℕ} (inside : ∀ a ∈ S, a≤Y) (h : ℕ) :
    cumulative S h (Y+h)=h*S.card := by
  have eq : count S Y = S.card := by
    unfold count
    rw [filter_eq_self.mpr inside]
  exact le_antisymm (mass_le S h (Y+h)) (by simpa only [eq] using prefix_le S h Y)

/-- Exact centered square budget. Multiplication by T keeps the source
identity free of divisions, even if the input is empty. -/
theorem centered_variance {S : Finset ℕ} (sid : IsSidon (S:Set ℕ))
    {Y : ℕ} (inside : ∀ a ∈ S, a≤Y) (h : ℕ) :
    (∑ t ∈ range (Y+h),
      (((Y+h:ℕ):ℝ)*(window S h t).card - (h:ℝ)*S.card)^2) ≤ remainder S h (Y+h) := by
  let T := Y+h
  let g (t : ℕ) : ℝ := (window S h t).card
  let m : ℝ := (h:ℝ)*S.card
  have mass : (∑ t ∈ range T, g t)=m := by
    dsimp only [g,m]
    exact_mod_cast complete_mass inside h
  have cap : (∑ t ∈ range T, g t^2) ≤ ((h*S.card+2*h.choose 2:ℕ):ℝ) := by
    dsimp only [g]
    exact_mod_cast window_square_sum sid h T
  change (∑ t ∈ range T, ((T:ℝ)*g t-m)^2) ≤ remainder S h T
  calc
    _ = ∑ t ∈ range T, ((T:ℝ)^2*g t^2- (2*(T:ℝ)*m)*g t + m^2) := by
      apply sum_congr rfl
      intro t _
      ring
    _ = (T:ℝ)^2*(∑ t ∈ range T, g t^2)-(2*(T:ℝ)*m)*m+(T:ℝ)*m^2 := by
      rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,mass]
      simp
    _ ≤ _ := by
      dsimp only [remainder,m]
      nlinarith only [mul_le_mul_of_nonneg_left cap (sq_nonneg (T:ℝ))]

/-- Squared prefix discrepancy from the uniform mean, with the exact
finite variance on the right. -/
theorem centered_count_cauchy {S : Finset ℕ} (sid : IsSidon (S:Set ℕ))
    {Y : ℕ} (inside : ∀ a ∈ S, a≤Y) (h : ℕ) {k : ℕ} (hk : k≤Y+h) :
    (centered S h (Y+h) k)^2 ≤ (k:ℝ)*remainder S h (Y+h) := by
  let T := Y+h
  let g (t : ℕ) : ℝ := (T:ℝ)*(window S h t).card-(h:ℝ)*S.card
  have eq : centered S h T k = ∑ t ∈ range k, g t := by
    simp [centered,cumulative,g,sum_sub_distrib,←mul_sum,nsmul_eq_mul]
  have cs := sum_mul_sq_le_sq_mul_sq (range k) (fun _ => (1:ℝ)) g
  have cs_bound : (∑ t ∈ range k, g t)^2 ≤ (k:ℝ)*(∑ t ∈ range k, g t^2) := by
    simpa using cs
  have small : (∑ t ∈ range k, g t^2) ≤ ∑ t ∈ range T, g t^2 :=
    sum_le_sum_of_subset_of_nonneg (fun _ hi => mem_range.mpr ((mem_range.mp hi).trans_le hk))
      (by intros; positivity)
  change (centered S h T k)^2 ≤ _
  rw [eq]
  exact cs_bound.trans (mul_le_mul_of_nonneg_left
    (small.trans (centered_variance sid inside h)) (Nat.cast_nonneg k))

/-- Hardy's estimate for centered cumulative counts. -/
theorem centered_hardy {S : Finset ℕ} (sid : IsSidon (S:Set ℕ))
    {Y : ℕ} (inside : ∀ a ∈ S, a≤Y) (h : ℕ) :
    (∑ i ∈ range (Y+h), (centered S h (Y+h) (i+1))^2/
      (((i:ℝ)+1)*((i:ℝ)+1+1))) ≤ 4*remainder S h (Y+h) := by
  let T := Y+h
  let f (k : ℕ) : ℝ := (T:ℝ)*(window S h (k-1)).card - (h:ℝ)*S.card
  let F := centered S h T
  have zero : F 0=0 := by simp [F,centered,cumulative]
  have step (k : ℕ) : F (k+1)=F k+f (k+1) := by
    simp only [F,f,centered,cumulative,sum_range_succ,Nat.cast_add,Nat.cast_succ,
      Nat.add_one_sub_one]
    ring
  have hard := discrete_hardy_with_endpoint zero step T
  have last : 0≤4*F T^2/(2*(T:ℝ)+1) := by positivity
  have cap : (∑ i ∈ range T, f (i+1)^2) ≤ remainder S h T := by
    simpa only [f,Nat.add_one_sub_one] using centered_variance sid inside h
  change (∑ i ∈ range T,F (i+1)^2/(((i:ℝ)+1)*((i:ℝ)+1+1)))≤_
  linarith only [hard,last,cap]

private theorem point_guard {v g m k h : ℝ} (hv : 0≤v)
    (upper : v≤g+(k+h)*m) (hk : 0<k) (hh : 0≤h) (small : h≤k) :
    v^2/(k*(k+1)) ≤ 8*(g^2/((k+h)*(k+h+1))+m^2) := by
  have tk : 0<k+h := by linarith
  have den : 0<(k+h)*(k+h+1) := by positivity
  have d0 : 0<k*(k+1) := by positivity
  have sq : v^2≤2*(g^2+((k+h)*m)^2) := by
    nlinarith only [pow_le_pow_left₀ hv upper 2,sq_nonneg (g-(k+h)*m)]
  have large : (k+h)*(k+h+1) ≤ 4*(k*(k+1)) := by
    have one : k+h≤2*k := by linarith
    have two : k+h+1 ≤2*(k+1) := by linarith
    nlinarith only [mul_le_mul one two (by positivity) (by positivity)]
  have num : 4*v^2≤8*(g^2+((k+h)*(k+h+1))*m^2) := by
    nlinarith only [sq,mul_nonneg tk.le (sq_nonneg m)]
  calc
    _ ≤ (4*v^2)/((k+h)*(k+h+1)) := by
      apply (div_le_div_iff₀ d0 den).2
      nlinarith only [mul_le_mul_of_nonneg_left large (sq_nonneg v)]
    _ ≤ (8*(g^2+((k+h)*(k+h+1))*m^2))/((k+h)*(k+h+1)) :=
      div_le_div_of_nonneg_right num den.le
    _ = _ := by field_simp [ne_of_gt den] <;> ring

/-- An exact ordinary-count bound sufficient to force vanishing of the
weighted moment on every intermediate power window when |S| / √Y → 1.
Here X≤Z≤Y and h≤X, and no primality or constructive model is used. -/
theorem backward_count_budget {S : Finset ℕ} (sid : IsSidon (S:Set ℕ))
    {Y X Z h : ℕ} (inside : ∀ a ∈ S, a≤Y) (hh : 0<h) (hx : h≤X) (hz : Z≤Y) :
    (∑ k ∈ Ico X Z, (((Y+h:ℕ):ℝ)*h*(count S k:ℝ))^2/((k:ℝ)*(k+1))) ≤
      8*(4*remainder S h (Y+h)+(Z:ℝ)*((h:ℝ)*S.card)^2) := by
  classical
  let T := Y+h
  let m : ℝ := (h:ℝ)*S.card
  let sh (k : ℕ) := k+h-1
  let Q (i : ℕ) := centered S h T (i+1)^2/(((i:ℝ)+1)*((i:ℝ)+1+1))
  have succ (k : ℕ) : sh k+1=k+h := by dsimp [sh]; omega
  have incl : (Ico X Z).image sh ⊆ range T := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    have up := (mem_Ico.mp hk).2
    exact mem_range.mpr (by dsimp [sh,T]; omega)
  have sumQ : (∑ k ∈ Ico X Z,Q (sh k))≤4*remainder S h T := by
    calc
      _ = ∑ i ∈ (Ico X Z).image sh,Q i := by
        rw [sum_image]
        intro a _ b _ eq
        dsimp [sh] at eq
        omega
      _ ≤ ∑ i ∈ range T,Q i := sum_le_sum_of_subset_of_nonneg incl (by intros; dsimp [Q]; positivity)
      _ ≤ _ := centered_hardy sid inside h
  have point (k : ℕ) (hk : k∈Ico X Z) :
      ((T:ℝ)*h*(count S k:ℝ))^2/((k:ℝ)*(k+1)) ≤ 8*(Q (sh k)+m^2) := by
    have hkn := hx.trans (mem_Ico.mp hk).1
    have upper : (T:ℝ)*h*(count S k:ℝ)≤centered S h T (k+h)+((k:ℝ)+h)*m := by
      have small : (h:ℝ)*(count S k:ℝ)≤(cumulative S h (k+h):ℝ) := by
        exact_mod_cast prefix_le S h k
      dsimp only [centered,m]
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg T)]
    have index : (sh k:ℝ)+1=(k:ℝ)+h := by exact_mod_cast succ k
    dsimp only [Q]
    rw [succ k,index]
    exact point_guard (by positivity) upper
      (by exact_mod_cast (lt_of_lt_of_le hh hkn)) (by positivity) (by exact_mod_cast hkn)
  have all := sum_le_sum (s:=Ico X Z) point
  rw [←mul_sum,sum_add_distrib] at all
  have size : (∑ _k ∈ Ico X Z,m^2)≤(Z:ℝ)*m^2 := by
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg m)
    exact_mod_cast Nat.sub_le Z X
  change (∑ k ∈ Ico X Z, ((T:ℝ)*h*(count S k:ℝ))^2/((k:ℝ)*(k+1)))≤_
  exact all.trans (mul_le_mul_of_nonneg_left (add_le_add sumQ size) (by norm_num))

end W96PeakCentered
