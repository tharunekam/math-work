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
    _ ≤ (c₀:ℝ)+(C+ε*n) := add_le_add_left (hC n) _
    _ = _ := by ring

end OMA.CoinWordGrowth489584

#print axioms OMA.CoinWordGrowth489584.affine_power_linear
#print axioms OMA.CoinWordGrowth489584.exists_uniform_link_scale
#print axioms OMA.CoinWordGrowth489584.affine_error_of_word_sandwich
