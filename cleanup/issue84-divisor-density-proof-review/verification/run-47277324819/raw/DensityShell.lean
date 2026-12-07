import ShellCounts

namespace A382837Density

open A071324.Density A071324.PrimeShell Finset Filter
open scoped Topology BigOperators

theorem reciprocalMass_multiple_tail_le (M V : ℕ) (hV : 0 < V) :
    reciprocalMass V (M*V) ≤ (M : ℝ) := by
  have hv : 0 < (V : ℝ) := by exact_mod_cast hV
  have hsub : primesBetween V (M*V) ⊆ Ioc 0 (M*V) := by
    intro p hp
    obtain ⟨hi,pp⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨pp.pos, (mem_Ioc.mp hi).2⟩
  calc
    reciprocalMass V (M*V) ≤ ∑ _p ∈ primesBetween V (M*V), (1:ℝ)/V := by
      apply sum_le_sum
      intro p hp
      apply one_div_le_one_div_of_le hv
      exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le
    _ ≤ ∑ _p ∈ Ioc 0 (M*V), (1:ℝ)/V :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = (M:ℝ) := by
      simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, Nat.cast_mul]
      field_simp

theorem exists_shell_with_multiplier (Y C M : ℕ) (hY : 2 ≤ Y) (hM : 1 ≤ M) :
    ∃ V : ℕ, Y^(C+1) < V ∧ (1:ℝ)/2 ≤ reciprocalMass (Y^(C+1)) V ∧
      reciprocalMass (Y^(C+1)) V ≤ 1 ∧
      Real.exp (-2*(2*((C+1:ℕ):ℝ)+1+(M:ℝ))) ≤ emptyShellWeight Y (M*V) := by
  let U := Y^(C+1)
  have hYU : Y ≤ U := by
    have hpow : 0 < Y^C := pow_pos (by omega) C
    simpa only [U,pow_succ,one_mul] using (Nat.mul_le_mul_right Y (show 1 ≤ Y^C by omega))
  obtain ⟨V,hUV,hh,hcap⟩ := exists_reciprocalMass_cutoff U (by omega)
  have hVZ : V ≤ M*V := by simpa using Nat.mul_le_mul_right V hM
  refine ⟨V,hUV,hh,hcap,?_⟩
  have hb : reciprocalMass Y (M*V) ≤ 2*((C+1:ℕ):ℝ)+1+(M:ℝ) := by
    rw [reciprocalMass_split hYU (hUV.le.trans hVZ), reciprocalMass_split hUV.le hVZ,
      ← add_assoc]
    exact add_le_add (add_le_add (reciprocalMass_power_le Y C hY) hcap)
      (reciprocalMass_multiple_tail_le M V (by omega))
  exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_twice_mass_le_weight Y (M*V))

def selectedShellAt (empty : Bool) (Y U V Z n : ℕ) : Prop :=
  if empty then shellZero Y Z n else shellOne Y U V Z n

noncomputable def armWeightAt (empty : Bool) (Y U V Z : ℕ) : ℝ :=
  if empty then emptyShellWeight Y Z else emptyShellWeight Y Z * reciprocalMass U V

theorem tendsto_selectedShellAt_cell (empty : Bool) (Y U V Z S : ℕ)
    (hYU : Y ≤ U) (hVZ : V ≤ Z) :
    Tendsto (freq (fun n => inValuationCell Y S n ∧ selectedShellAt empty Y U V Z n)) atTop
      (𝓝 (periodMean (inValuationCell Y S) (valuationCellModulus Y S) * armWeightAt empty Y U V Z)) := by
  have hm : 0 < valuationCellModulus Y S :=
    prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _
  cases empty with
  | false =>
    simp only [selectedShellAt, armWeightAt, Bool.false_eq_true, ↓reduceIte]
    apply tendsto_inter_shellOne hm (inValuationCell_periodic Y S) hYU hVZ
    intro p hp
    obtain ⟨hi,pp⟩ := mem_filter.mp hp
    exact valuationCellModulus_coprime_prime_mul_shellModulus pp
      (lt_of_le_of_lt hYU (mem_Ioc.mp hi).1)
  | true =>
    simpa only [selectedShellAt, armWeightAt, ↓reduceIte, shellZero_periodMean] using
      A071324.CRT.tendsto_freq_inter hm (shellModulus_pos Y Z)
        (inValuationCell_periodic Y S) (shellZero_periodic Y Z)
        (valuationCellModulus_coprime_shellModulus Y S Z)

theorem half_weight_le_armWeightAt (empty : Bool) (Y U V Z : ℕ)
    (h : (1:ℝ)/2 ≤ reciprocalMass U V) :
    emptyShellWeight Y Z / 2 ≤ armWeightAt empty Y U V Z := by
  have hw := (Real.exp_pos _).trans_le (exp_neg_twice_mass_le_weight Y Z)
  cases empty with
  | true => simp only [armWeightAt, ↓reduceIte]; linarith
  | false =>
    simp only [armWeightAt, Bool.false_eq_true, ↓reduceIte]
    linarith [mul_le_mul_of_nonneg_left h hw.le]

def selectedCellPeriod (Y S Z : ℕ) : ℕ := valuationCellModulus Y S * shellModulus Y Z ^ 2

theorem selectedCellPeriod_pos (Y S Z : ℕ) : 0 < selectedCellPeriod Y S Z := by
  have hm : 0 < valuationCellModulus Y S :=
    prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _
  exact Nat.mul_pos hm (pow_pos (shellModulus_pos Y Z) _)

theorem selectedCellPeriod_coprime {Y S Z p : ℕ} (hYZ : Y ≤ Z) (hp : p.Prime) (hZp : Z < p) :
    (selectedCellPeriod Y S Z).Coprime p := by
  have hL : (shellModulus Y Z).Coprime p := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    have hqZ := (mem_Ioc.mp (mem_filter.mp hq).1).2
    exact (Nat.coprime_primes (mem_filter.mp hq).2 hp).mpr (by omega)
  exact Nat.coprime_mul_iff_left.mpr ⟨valuationCellModulus_coprime_prime hp (lt_of_le_of_lt hYZ hZp), hL.pow_left _⟩

private theorem periodic_of_dvd {P : ℕ → Prop} {m d : ℕ} (hp : Function.Periodic P m)
    (hd : m ∣ d) : Function.Periodic P d := by
  obtain ⟨k,rfl⟩ := hd
  simpa only [Nat.nsmul_eq_mul, Nat.mul_comm k m] using hp.nsmul k

theorem selectedShellAt_cell_periodic (empty : Bool) (Y U V Z S : ℕ)
    (hYU : Y ≤ U) (hVZ : V ≤ Z) : Function.Periodic
      (fun n => inValuationCell Y S n ∧ selectedShellAt empty Y U V Z n) (selectedCellPeriod Y S Z) := by
  let D := selectedCellPeriod Y S Z
  let L := shellModulus Y Z
  have hL : L ∣ D := by
    apply dvd_mul_of_dvd_right _ (valuationCellModulus Y S)
    change L ∣ L^2
    rw [pow_two]
    exact dvd_mul_right L L
  have hc : Function.Periodic (inValuationCell Y S) D :=
    periodic_of_dvd (inValuationCell_periodic Y S) (dvd_mul_right _ _)
  have hf (p : ℕ) (hp : p ∈ primesBetween U V) : Function.Periodic (fixedShell Y Z p) D := by
    obtain ⟨hi,pp⟩ := mem_filter.mp hp
    have hq : p ∈ primesBetween Y Z := mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨lt_of_le_of_lt hYU (mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2.trans hVZ⟩, pp⟩
    apply periodic_of_dvd (fixedShell_periodic hq)
    apply dvd_mul_of_dvd_right _ (valuationCellModulus Y S)
    rw [pow_two, Nat.mul_comm p (shellModulus Y Z)]
    exact Nat.mul_dvd_mul_left _ (dvd_shellModulus hq)
  intro n
  change (inValuationCell Y S (n+D) ∧ selectedShellAt empty Y U V Z (n+D)) = _
  rw [hc n]
  cases empty with
  | true => simp only [selectedShellAt, ↓reduceIte, periodic_of_dvd (shellZero_periodic Y Z) hL n]
  | false =>
    simp only [selectedShellAt, Bool.false_eq_true, ↓reduceIte]
    have he : shellOne Y U V Z (n+D) ↔ shellOne Y U V Z n := by
      change (∃ p ∈ primesBetween U V, fixedShell Y Z p (n+D)) ↔
        (∃ p ∈ primesBetween U V, fixedShell Y Z p n)
      constructor <;> rintro ⟨p,hp,hn⟩ <;> refine ⟨p,hp,?_⟩
      · rwa [← hf p hp n]
      · rwa [hf p hp n]
    rw [he]

end A382837Density
