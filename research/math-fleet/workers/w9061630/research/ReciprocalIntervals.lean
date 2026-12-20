import MertensWeight
import ReciprocalMargin

/-! The two disjoint prime intervals that give more than half a unit of reciprocal mass. -/

namespace Erdos358FirstMoment

open Filter Finset

def primesBetween (a b : ℕ) : Finset ℕ := (Ioc a b).filter Nat.Prime

noncomputable def logMass (a b : ℕ) : ℝ :=
  ∑ p ∈ primesBetween a b, Real.log p / (p:ℝ)

noncomputable def recipMass (a b : ℕ) : ℝ :=
  ∑ p ∈ primesBetween a b, 1 / (p:ℝ)

theorem sum_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ p ∈ primesBetween a c, f p) =
      (∑ p ∈ primesBetween a b, f p) + ∑ p ∈ primesBetween b c, f p := by
  classical
  have dis : Disjoint (primesBetween a b) (primesBetween b c) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [primesBetween,Finset.mem_filter,Finset.mem_Ioc] at hp hq
    omega
  have cover : primesBetween a c = primesBetween a b ∪ primesBetween b c := by
    ext p
    simp only [Finset.mem_union,primesBetween,Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hap,hpc⟩,prime⟩
      by_cases hpb : p ≤ b
      · exact Or.inl ⟨⟨hap,hpb⟩,prime⟩
      · exact Or.inr ⟨⟨by omega,hpc⟩,prime⟩
    · rintro (⟨⟨h1,h2⟩,hp⟩|⟨⟨h1,h2⟩,hp⟩)
      · exact ⟨⟨h1,h2.trans hbc⟩,hp⟩
      · exact ⟨⟨hab.trans_lt h1,h2⟩,hp⟩
  rw [cover,Finset.sum_union dis]

theorem logMass_le (a b : ℕ) : logMass a b ≤ Real.log b * recipMass a b := by
  unfold logMass recipMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hI,hP⟩ := Finset.mem_filter.mp hp
  have hbp := (Finset.mem_Ioc.mp hI).2
  have hpr : 0 < (p:ℝ) := by exact_mod_cast hP.pos
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (Real.log_le_log hpr (by exact_mod_cast hbp)) hpr.le

theorem weighted_span {C : ℝ}
    (hc : ∀ m : ℕ, 1 ≤ m → |logMass 0 m - Real.log m| ≤ C)
    {n : ℕ} (hn : 1 ≤ n) {a b : ℕ} (hab : a ≤ b) :
    ((b:ℝ)-(a:ℝ))*Real.log n-2*C ≤
      ((b:ℝ)*Real.log n)*recipMass (n^a) (n^b) := by
  have npos : 0<n := by omega
  have error (k : ℕ) : |logMass 0 (n^k) - (k:ℝ)*Real.log n| ≤ C := by
    simpa only [Nat.cast_pow,Real.log_pow] using
      hc (n^k) (Nat.pow_pos npos)
  have low := (abs_le.mp (error b)).1
  have high := (abs_le.mp (error a)).2
  have add : logMass 0 (n^b) = logMass 0 (n^a) + logMass (n^a) (n^b) :=
    sum_split _ (Nat.zero_le _) (Nat.pow_le_pow_right npos hab)
  have diff : ((b:ℝ)-(a:ℝ))*Real.log n-2*C ≤ logMass (n^a) (n^b) := by
    linarith only [low,high,add]
  apply diff.trans
  simpa only [Nat.cast_pow,Real.log_pow] using logMass_le (n^a) (n^b)

/-- All sufficiently large integral scales have reciprocal prime mass at least
53/100 between their fifty-second and ninety-ninth powers. -/
theorem eventually_prime_window :
    ∀ᶠ n : ℕ in atTop, (53:ℝ)/100 ≤ recipMass (n^52) (n^99) := by
  obtain ⟨C,_,hc⟩ := Mertens.integer_weight_bound
  have log_inf : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [log_inf.eventually_ge_atTop (max (4*C) 1),eventually_ge_atTop (2:ℕ)]
    with n hL hn
  have hp : 0<n := by omega
  have Lpos : 0 < Real.log (n:ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hL)
  have herr : 4*C ≤ Real.log (n:ℝ) := (le_max_left _ _).trans hL
  have hC : ∀ m : ℕ, 1 ≤ m → |logMass 0 m-Real.log m| ≤ C := hc
  have A := weighted_span hC (show 1≤n by omega) (by decide : 52≤76)
  have B := weighted_span hC (show 1≤n by omega) (by decide : 76≤99)
  norm_num at A B
  have join : recipMass (n^52) (n^99) =
      recipMass (n^52) (n^76) + recipMass (n^76) (n^99) :=
    sum_split _ (Nat.pow_le_pow_right hp (by decide : 52≤76))
      (Nat.pow_le_pow_right hp (by decide : 76≤99))
  rw [join]
  apply two_interval_margin Lpos herr <;> linarith only [A,B]

end Erdos358FirstMoment

#print axioms Erdos358FirstMoment.sum_split
#print axioms Erdos358FirstMoment.weighted_span
#print axioms Erdos358FirstMoment.eventually_prime_window
