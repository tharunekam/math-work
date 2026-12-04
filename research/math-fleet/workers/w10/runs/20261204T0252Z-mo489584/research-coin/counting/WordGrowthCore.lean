import Mathlib

namespace OMA.CoinWordGrowth489584

/-- A power cutoff for every natural X, including points between consecutive
perfect powers. The coefficient is independent of X. -/
theorem exists_power_cutoff (l X : ℕ) (hl : 0 < l) :
    ∃ y : ℕ, 0 < y ∧ X ≤ y^l ∧ y^l ≤ 2^l*(X+1) := by
  have hex : ∃ y : ℕ, 0 < y ∧ X ≤ y^l :=
    ⟨X+1,by omega,(Nat.le_succ _).trans (Nat.le_self_pow (by omega : l ≠ 0) _)⟩
  let y := Nat.find hex
  obtain ⟨hy,hX⟩ : 0 < y ∧ X ≤ y^l := Nat.find_spec hex
  refine ⟨y,hy,hX,?_⟩
  by_cases hy1 : y = 1
  · rw [hy1,one_pow]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  · have hy2 : 0 < y-1 := by omega
    have hsmall : (y-1)^l < X := by
      by_contra! h
      have := Nat.find_min' hex ⟨hy2,h⟩
      change y ≤ y-1 at this
      omega
    calc
      _ ≤ (2*(y-1))^l := Nat.pow_le_pow_left (by omega) _
      _ = _ := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- Absorb the first-failure term in the unrestricted word count. -/
theorem critical_power_bound (h m s l U V : ℕ) (hl : h+1 ≤ l)
    (hm : m^(h+1) ≤ U+(h+1)*s*m^h) (hs : s^l ≤ V) :
    m^(h+1) ≤ 2*U+(2*(h+1))^(h+1)*(V+1) := by
  by_cases hsmall : m ≤ 2*(h+1)*s
  · have hs' : s^(h+1) ≤ V+1 := by
      by_cases hz : s = 0
      · simp [hz]
      · exact (Nat.pow_le_pow_right (by omega : 0 < s) hl).trans (hs.trans (Nat.le_succ _))
    calc
      _ ≤ (2*(h+1)*s)^(h+1) := Nat.pow_le_pow_left hsmall _
      _ = (2*(h+1))^(h+1)*s^(h+1) := mul_pow _ _ _
      _ ≤ (2*(h+1))^(h+1)*(V+1) := Nat.mul_le_mul_left _ hs'
      _ ≤ _ := Nat.le_add_left _ _
  · have hh := Nat.mul_le_mul_right (m^h) (show 2*(h+1)*s ≤ m by omega)
    have hhalf : 2*((h+1)*s*m^h) ≤ m^(h+1) := by
      calc
        _ = (2*(h+1)*s)*m^h := by ring
        _ ≤ m*m^h := hh
        _ = _ := by rw [pow_succ,Nat.mul_comm]
    omega

/-- Critical global growth with coefficients fixed across all amounts. -/
theorem critical_power_linear (h l U V : ℕ) (hl : h+1 ≤ l) (M L : ℕ → ℕ)
    (hm : ∀ n, (M n)^(h+1) ≤ U*(n+1)+(h+1)*L n*(M n)^h)
    (hs : ∀ n, (L n)^l ≤ V*(n+1)) :
    ∃ C : ℕ, ∀ n, (M n)^(h+1) ≤ C*(n+1) := by
  refine ⟨2*U+(2*(h+1))^(h+1)*(V+1),?_⟩
  intro n
  have hh := critical_power_bound h (M n) (L n) l _ _ hl (hm n) (hs n)
  have hv : V*(n+1)+1 ≤ (V+1)*(n+1) := by rw [Nat.succ_mul]; omega
  calc
    _ ≤ _ := hh
    _ ≤ 2*(U*(n+1))+(2*(h+1))^(h+1)*((V+1)*(n+1)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _
    _ = _ := by ring

/-- An elementary fixed-threshold substitute for comparing real fractional
powers. For every integer coefficient, the lower-order term is at most the
scale plus an absolute constant, independent of the scale. -/
theorem subcritical_product (h l CM CL v m s X : ℕ) (hl : h+2 ≤ l)
    (hm : m^(h+1) ≤ CM*X) (hs : s^l ≤ CL*X) :
    let F := v*(CM+1)
    let D := v*F^h
    let T := (CL+1)*D
    v*m^h*s ≤ D*T^(h+1) + X := by
  dsimp only
  let F := v*(CM+1)
  let D := v*F^h
  let T := (CL+1)*D
  change v*m^h*s ≤ D*T^(h+1)+X
  by_cases hlarge : F*s ≤ m
  · have hbound : (CM+1)*(v*m^h*s) ≤ (CM+1)*X := calc
      _ = (F*s)*m^h := by dsimp [F]; ring
      _ ≤ m*m^h := Nat.mul_le_mul_right _ hlarge
      _ = m^(h+1) := by rw [pow_succ,Nat.mul_comm]
      _ ≤ CM*X := hm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
    exact (Nat.le_of_mul_le_mul_left hbound (by omega)).trans (Nat.le_add_left _ _)
  · have hb : v*m^h*s ≤ D*s^(h+1) := calc
      _ ≤ v*(F*s)^h*s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by omega : m ≤ F*s) h))
      _ = _ := by dsimp [D]; rw [mul_pow,pow_succ]; ring
    by_cases hsmall : s ≤ T
    · exact hb.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall _)).trans
        (Nat.le_add_right _ _))
    · have hsp : 0 < s := by omega
      have hbound : (CL+1)*(D*s^(h+1)) ≤ (CL+1)*X := calc
        _ = T*s^(h+1) := by dsimp [T]; ring
        _ ≤ s*s^(h+1) := Nat.mul_le_mul_right _ (by omega)
        _ = s^(h+2) := by rw [show h+2=(h+1)+1 by omega, pow_succ s (h+1),Nat.mul_comm]
        _ ≤ s^l := Nat.pow_le_pow_right hsp hl
        _ ≤ CL*X := hs
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
      exact hb.trans ((Nat.le_of_mul_le_mul_left hbound (by omega)).trans (Nat.le_add_left _ _))

/-- The little-o bound in precisely the affine-error form required by the
finite Laplace lemma. -/
theorem subcritical_affine_error (h l CM CL : ℕ) (hl : h+2 ≤ l) (M L : ℕ → ℕ)
    (hm : ∀ n, (M n)^(h+1) ≤ CM*(n+1)) (hs : ∀ n, (L n)^l ≤ CL*(n+1)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      (((M n)^h*L n : ℕ):ℝ) ≤ C+ε*(n:ℝ) := by
  intro ε he
  obtain ⟨v,hv⟩ := exists_nat_gt (1/ε)
  have hvpos : 0 < (v:ℝ) := (div_pos zero_lt_one he).trans hv
  have hrec : 1/(v:ℝ) ≤ ε := (div_le_iff₀ hvpos).2 (by
    have hh := (div_lt_iff₀ he).1 hv
    linarith)
  let F := v*(CM+1)
  let D := v*F^h
  let T := (CL+1)*D
  let C₀ := D*T^(h+1)+1
  refine ⟨(C₀:ℝ)/v,?_⟩
  intro n
  have hn := subcritical_product h l CM CL v (M n) (L n) (n+1) hl (hm n) (hs n)
  have hn' : v*((M n)^h*L n) ≤ C₀+n := by
    change v*(M n)^h*L n ≤ D*T^(h+1)+(n+1) at hn
    dsimp [C₀]
    simpa only [Nat.mul_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hn
  have hc : (v:ℝ)*(((M n)^h*L n : ℕ):ℝ) ≤ (C₀:ℝ)+n := by exact_mod_cast hn'
  calc
    _ ≤ ((C₀:ℝ)+n)/v := (le_div_iff₀ hvpos).2 (by simpa only [mul_comm] using hc)
    _ = (C₀:ℝ)/v+(1/(v:ℝ))*(n:ℝ) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hrec (Nat.cast_nonneg n))

end OMA.CoinWordGrowth489584

#print axioms OMA.CoinWordGrowth489584.exists_power_cutoff
#print axioms OMA.CoinWordGrowth489584.critical_power_bound
#print axioms OMA.CoinWordGrowth489584.critical_power_linear
#print axioms OMA.CoinWordGrowth489584.subcritical_product
#print axioms OMA.CoinWordGrowth489584.subcritical_affine_error

/- Append after IntegerWordGrowth. -/
namespace OMA.CoinWordGrowth489584

theorem affine_power_linear (a c h C : ℕ) (M : ℕ → ℕ)
    (hm : ∀ n, (M n)^h ≤ C*(n+1)) :
    ∃ K : ℕ, ∀ n, (a+c*M n)^h ≤ K*(n+1) := by
  refine ⟨(a+c)^h*(C+1),?_⟩
  intro n
  let z := max 1 (M n)
  have hz : 1 ≤ z := le_max_left _ _
  have hzm : M n ≤ z := le_max_right _ _
  have hbase : a+c*M n ≤ (a+c)*z := by
    have ha : a ≤ a*z := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left a hz
    rw [Nat.add_mul]
    exact Nat.add_le_add ha (Nat.mul_le_mul_left c hzm)
  have hzp : z^h ≤ (C+1)*(n+1) := by
    by_cases hp : 1 ≤ M n
    · rw [show z = M n from max_eq_right hp]
      exact (hm n).trans (Nat.mul_le_mul_right (n+1) (Nat.le_succ _))
    · have hz1 : z = 1 := max_eq_left (by omega)
      rw [hz1,one_pow]
      exact Nat.mul_pos (by omega) (by omega)
  calc
    _ ≤ ((a+c)*z)^h := Nat.pow_le_pow_left hbase h
    _ = (a+c)^h*z^h := mul_pow _ _ _
    _ ≤ (a+c)^h*((C+1)*(n+1)) := Nat.mul_le_mul_left _ hzp
    _ = _ := by ring

/-- The integer upper root required by the positive and negative partner
bounds can be chosen at every actual p-scaled prefix. -/
theorem exists_uniform_link_scale (l p a c : ℕ) (hl : 0 < l) :
    ∃ (Y : ℕ → ℕ) (C : ℕ), (∀ n, 0 < Y n ∧ p*n ≤ (Y n)^l) ∧
      ∀ n, (a+c*Y n)^l ≤ C*(n+1) := by
  classical
  choose Y hY using fun n : ℕ => exists_power_cutoff l (p*n) hl
  have hpow (n : ℕ) : (Y n)^l ≤ (2^l*(p+1))*(n+1) := calc
    _ ≤ 2^l*(p*n+1) := (hY n).2.2
    _ ≤ 2^l*((p+1)*(n+1)) := Nat.mul_le_mul_left _ (by ring_nf; omega)
    _ = _ := by ring
  obtain ⟨C,hC⟩ := affine_power_linear a c l _ Y hpow
  exact ⟨Y,C,fun n => ⟨(hY n).1,(hY n).2.1⟩,hC⟩

/-- A finite sandwich with fixed additive exceptions and error coefficients
supplies the real affine-error premise of the analytic moment theorem. -/
theorem affine_error_of_word_sandwich (h l CM CL a b c₀ c₁ : ℕ)
    (hl : h+2 ≤ l) (M L : ℕ → ℕ) (B : ℕ → ℝ) (slope : ℝ)
    (hm : ∀ n, (M n)^(h+1) ≤ CM*(n+1))
    (hs : ∀ n, (L n)^l ≤ CL*(n+1))
    (herr : ∀ n : ℕ, |B n - slope*(n:ℝ)| ≤
      ((c₀+c₁*(a+M n)^h*(b+L n) : ℕ):ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |B n-slope*(n:ℝ)| ≤ C+ε*(n:ℝ) := by
  obtain ⟨CM',hM'⟩ := affine_power_linear a 1 (h+1) CM M hm
  obtain ⟨CL',hL'⟩ := affine_power_linear (c₁*b) c₁ l CL L hs
  intro ε he
  obtain ⟨C,hC⟩ := subcritical_affine_error h l CM' CL' hl
    (fun n => a+1*M n) (fun n => c₁*b+c₁*L n) hM' hL' ε he
  refine ⟨(c₀:ℝ)+C,?_⟩
  intro n
  have heq : c₀+c₁*(a+M n)^h*(b+L n) =
      c₀+(a+1*M n)^h*(c₁*b+c₁*L n) := by ring
  calc
    _ ≤ _ := herr n
    _ = (c₀:ℝ)+(((a+1*M n)^h*(c₁*b+c₁*L n):ℕ):ℝ) := by rw [heq,Nat.cast_add]
    _ ≤ (c₀:ℝ)+(C+ε*n) := add_le_add le_rfl (hC n)
    _ = _ := by ring

end OMA.CoinWordGrowth489584

#print axioms OMA.CoinWordGrowth489584.affine_power_linear
#print axioms OMA.CoinWordGrowth489584.exists_uniform_link_scale
#print axioms OMA.CoinWordGrowth489584.affine_error_of_word_sandwich
