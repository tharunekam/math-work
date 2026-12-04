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
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hrec (Nat.cast_nonneg n)) _

end OMA.CoinWordGrowth489584

#print axioms OMA.CoinWordGrowth489584.exists_power_cutoff
#print axioms OMA.CoinWordGrowth489584.critical_power_bound
#print axioms OMA.CoinWordGrowth489584.critical_power_linear
#print axioms OMA.CoinWordGrowth489584.subcritical_product
#print axioms OMA.CoinWordGrowth489584.subcritical_affine_error
