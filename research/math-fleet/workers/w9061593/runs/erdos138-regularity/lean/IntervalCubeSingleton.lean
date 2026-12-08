import Good

namespace E138Regularity

open Finset
open scoped BigOperators

private theorem balanced_abs_le_one (χ : ℕ → Fin 2) (M t : ℕ) :
    |balanced χ M t| ≤ 1 := by
  have h₀ := density_nonneg χ M
  have h₁ := density_le_one χ M
  unfold balanced
  split
  · split <;> apply abs_le.mpr <;> constructor <;> linarith
  · simp

/-- The exact absolute mass of the original empirically balanced indicator. -/
theorem empirical_absolute_mass (χ : ℕ → Fin 2) {M : ℕ} (hm : 0<M) :
    (∑ t ∈ Icc 1 M, |balanced χ M t|) =
      2*(M:ℝ)*density χ M*(1-density χ M) := by
  classical
  let a := density χ M
  have alo : 0≤a := density_nonneg χ M
  have ahi : a≤1 := density_le_one χ M
  have hr : 0<(M:ℝ) := by exact_mod_cast hm
  have count : (((Icc 1 M).filter fun t => χ t=0).card : ℝ)=a*(M:ℝ) := by
    dsimp [a, density]
    field_simp
  have pt (t : ℕ) (ht : t∈Icc 1 M) :
      |balanced χ M t|=(if χ t=0 then (1:ℝ) else 0)*(1-2*a)+a := by
    rw [balanced, if_pos (mem_Icc.mp ht)]
    change |(if χ t=0 then 1 else 0)-a| = _
    by_cases h : χ t=0
    · rw [if_pos h, abs_of_nonneg (sub_nonneg.mpr ahi)]
      ring
    · rw [if_neg h, zero_sub, abs_neg, abs_of_nonneg alo]
      ring
  calc
    _ = ∑ t ∈ Icc 1 M, ((if χ t=0 then (1:ℝ) else 0)*(1-2*a)+a) :=
      sum_congr rfl pt
    _ = (((Icc 1 M).filter fun t => χ t=0).card : ℝ)*(1-2*a)+(M:ℝ)*a := by
      rw [sum_add_distrib, ←sum_mul]
      simp [sum_boole,Nat.card_Icc]
    _ = _ := by rw [count]; dsimp [a]; ring

/-- Keeping the empty vertex in the normalized estimate gives a uniform
upper bound in terms of the actual empirical colour deficit. -/
theorem integer_cube_le_empirical_absolute_mass {s P M : ℕ} (χ : ℕ → Fin 2)
    (hm : 0<M) (inside : 2*M<P+1) :
    integerCubeMass s M (balanced χ M) ≤
      ((P+1:ℕ):ℝ)^s * (2*(M:ℝ)*density χ M*(1-density χ M)) := by
  classical
  rw [←mass_eq s P M χ inside]
  let w (x : Fin (P+1)) (h : Fin s → Fin (P+1)) (J : Finset (Fin s)) :=
    balanced χ M (x+∑ i ∈ J,h i).val
  have endpoint (x : Fin (P+1)) (h : Fin s → Fin (P+1)) :
      (∏ J : Finset (Fin s), w x h J) ≤ |balanced χ M x.val| := by
    have cap : (∏ J ∈ (univ : Finset (Finset (Fin s))).erase ∅, |w x h J|) ≤ 1 :=
      prod_le_one (fun _ _ => abs_nonneg _) (fun J _ => balanced_abs_le_one χ M _)
    have origin : w x h ∅ = balanced χ M x.val := by simp [w]
    calc
      _ ≤ |∏ J : Finset (Fin s), w x h J| := le_abs_self _
      _ = ∏ J : Finset (Fin s), |w x h J| := abs_prod _ _
      _ = |w x h ∅| * ∏ J ∈ (univ : Finset (Finset (Fin s))).erase ∅, |w x h J| :=
        (mul_prod_erase _ _ (mem_univ (∅ : Finset (Fin s)))).symm
      _ ≤ |balanced χ M x.val| := by
        rw [origin]
        simpa using mul_le_mul_of_nonneg_left cap (abs_nonneg (balanced χ M x.val))
  have sumx : (∑ x : Fin (P+1), |balanced χ M x.val|) =
      ∑ t ∈ Icc 1 M, |balanced χ M t| := by
    rw [Fin.sum_univ_eq_sum_range]
    symm
    apply sum_subset
    · intro t ht
      exact mem_range.mpr (by have h:=mem_Icc.mp ht; omega)
    · intro t ht no
      have off : ¬(1≤t ∧ t≤M) := by simpa using no
      simp [balanced, off]
  change (∑ x : Fin (P+1), ∑ h : Fin s → Fin (P+1), ∏ J, w x h J) ≤ _
  calc
    _ ≤ ∑ x : Fin (P+1), ∑ _h : Fin s → Fin (P+1), |balanced χ M x.val| :=
      sum_le_sum (fun x _ => sum_le_sum (fun h _ => endpoint x h))
    _ = ((P+1:ℕ):ℝ)^s * (∑ x : Fin (P+1), |balanced χ M x.val|) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Finset.mul_sum]
    _ = _ := by rw [sumx,empirical_absolute_mass χ hm]

/-- Any genuinely positive registered normalized mass supplies a red
singleton at all scales where the specified length fits one point. -/
theorem red_singleton_of_short_length {M s : ℕ} (χ : ℕ → Fin 2) (hm : 0<M)
    {τ g : ℝ} (τpos : 0<τ) (gain : 2*(4:ℝ)^s*g≤τ)
    (short : g*(M:ℝ)^g≤1)
    (energy : (M:ℝ)^(s+1)*τ≤integerCubeMass s M (balanced χ M)) :
    ∃ b q m : ℕ, 0<q ∧ (∀ j<m, 1≤b+j*q ∧ b+j*q≤M) ∧
      g*(M:ℝ)^g≤(m:ℝ) ∧ (density χ M+g)*(m:ℝ) ≤
        (((range m).filter fun j => χ (b+j*q)=0).card:ℝ) := by
  classical
  obtain ⟨p,hp,inside,upper⟩ := Nat.exists_prime_lt_and_le_two_mul (2*M) (by omega)
  obtain ⟨P,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hr : 0<(M:ℝ) := by exact_mod_cast hm
  let a := density χ M
  have alo : 0≤a := density_nonneg χ M
  have ahi : a≤1 := density_le_one χ M
  have support := integer_cube_le_empirical_absolute_mass (s:=s) χ hm inside
  have up : ((P+1:ℕ):ℝ)≤4*(M:ℝ) := by exact_mod_cast (show P+1 ≤ 4*M by omega)
  have atom : 0≤2*(M:ℝ)*a*(1-a) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr.le) alo) (sub_nonneg.mpr ahi)
  have hpwr := pow_le_pow_left₀ (by positivity : 0≤((P+1:ℕ):ℝ)) up s
  have bound : (M:ℝ)^(s+1)*τ ≤ (M:ℝ)^(s+1)*(2*(4:ℝ)^s*a*(1-a)) := by
    calc
      _ ≤ _ := energy.trans support
      _ ≤ (4*(M:ℝ))^s*(2*(M:ℝ)*a*(1-a)) := mul_le_mul_of_nonneg_right hpwr atom
      _ = _ := by rw [mul_pow,pow_succ];ring
  have τle := (mul_le_mul_left (pow_pos hr (s+1))).mp bound
  have apos : 0<a := by
    by_contra! h
    have az : a=0 := le_antisymm h alo
    rw [az] at τle
    linarith
  have deficit : g≤1-a := by
    have relax := mul_le_mul_of_nonneg_right ahi (sub_nonneg.mpr ahi)
    have fac : 0 < 2*(4:ℝ)^s := by positivity
    apply (mul_le_mul_left fac).mp
    calc
      _ ≤ _ := gain.trans τle
      _ ≤ _ := by
        have t := mul_le_mul_of_nonneg_left relax fac.le
        simpa only [one_mul,mul_assoc] using t
  have nonempty : ((Icc 1 M).filter fun j => χ j=0).Nonempty := by
    apply card_pos.mp
    by_contra! z
    have cz : ((Icc 1 M).filter fun j => χ j=0).card=0 := by omega
    dsimp [a,density] at apos
    simp [cz] at apos
  obtain ⟨b,hb⟩ := nonempty
  obtain ⟨hb,red⟩ := mem_filter.mp hb
  refine ⟨b,1,1,by decide,?_,by simpa using short,?_⟩
  · intro j hj
    have : j=0 := by omega
    simpa [this] using mem_Icc.mp hb
  · have h : density χ M+g≤1 := by change a+g≤1;linarith
    simpa [red] using h

end E138Regularity
