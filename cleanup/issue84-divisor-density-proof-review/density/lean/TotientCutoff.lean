import PrimeTail
import TotientArm

/-! Finite prime products for the totient ratio and their divisor tails. -/

namespace A382837Density

open Finset A071324 A071324.PrimeShell

noncomputable def primeFactorWeight (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 - (1 : ℝ)/p)

noncomputable def totientCutoff (Z n : ℕ) : ℝ :=
  primeFactorWeight ((primesBetween 0 Z).filter (fun p => p ∣ n))

theorem totientRatio_eq_primeFactorWeight {n : ℕ} (hn : 0 < n) :
    totientRatio n = primeFactorWeight n.primeFactors := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  unfold totientRatio primeFactorWeight
  apply (div_eq_iff (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)).mpr
  rw [mul_comm]
  simpa only [one_div] using h

theorem primeFactorWeight_bounds (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    0 ≤ primeFactorWeight s ∧ primeFactorWeight s ≤ 1 ∧
    1 - primeFactorWeight s ≤ ∑ p ∈ s, (1 : ℝ)/p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [primeFactorWeight]
  | @insert p s hp ih =>
    have pp := hs p (mem_insert_self p s)
    obtain ⟨h0,h1,herr⟩ := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have hu : 0 ≤ (1 : ℝ)/p := by positivity
    have hu1 : (1 : ℝ)/p ≤ 1 := by
      apply (div_le_iff₀ (by exact_mod_cast pp.pos : 0 < (p : ℝ))).mpr
      simpa using (show (1 : ℝ) ≤ p by exact_mod_cast pp.one_le)
    have hw : primeFactorWeight (insert p s) = (1-(1 : ℝ)/p)*primeFactorWeight s := by
      simp only [primeFactorWeight, prod_insert hp]
    rw [hw, sum_insert hp]
    refine ⟨mul_nonneg (by linarith) h0, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (sub_le_self _ hu) h0).trans (by simpa using h1)
    · nlinarith only [herr, mul_nonneg hu (sub_nonneg.mpr h1)]

theorem totientCutoff_eq_filter {n : ℕ} (hn : 0 < n) (Z : ℕ) :
    totientCutoff Z n = primeFactorWeight (n.primeFactors.filter (· ≤ Z)) := by
  unfold totientCutoff
  apply congrArg primeFactorWeight
  ext p
  simp only [mem_filter, primesBetween, mem_Ioc, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨⟨_,hZ⟩,hp⟩,hd⟩
    exact ⟨⟨hp,hd,hn.ne'⟩,hZ⟩
  · rintro ⟨⟨hp,hd,_⟩,hZ⟩
    exact ⟨⟨⟨hp.pos,hZ⟩,hp⟩,hd⟩

theorem primeTail_eq_filter {n : ℕ} (hn : 0 < n) (Z : ℕ) :
    primeTail Z n = ∑ p ∈ n.primeFactors.filter (Z < ·), (1 : ℝ)/p := by
  unfold primeTail tailWindow
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, primesBetween, mem_Ioc, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨⟨hl,_⟩,hp⟩,hd⟩
    exact ⟨⟨hp,hd,hn.ne'⟩,hl⟩
  · rintro ⟨⟨hp,hd,_⟩,hl⟩
    exact ⟨⟨⟨hl,Nat.le_of_dvd hn hd⟩,hp⟩,hd⟩

theorem totientCutoff_sub_ratio_bounds {n : ℕ} (hn : 0 < n) (Z : ℕ) :
    0 ≤ totientCutoff Z n - totientRatio n ∧
      totientCutoff Z n - totientRatio n ≤ primeTail Z n := by
  let small := n.primeFactors.filter (· ≤ Z)
  let large := n.primeFactors.filter (Z < ·)
  have he : n.primeFactors = small ∪ large := by
    ext p
    constructor
    · intro hp
      by_cases h : p ≤ Z
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,lt_of_not_ge h⟩)
    · intro hp
      rcases mem_union.mp hp with h | h
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
  have hd : Disjoint small large := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (not_lt_of_ge (mem_filter.mp hp).2) (mem_filter.mp hq).2
  have hf : primeFactorWeight n.primeFactors = primeFactorWeight small * primeFactorWeight large := by
    rw [he]
    exact prod_union hd
  obtain ⟨hs0,hs1,_⟩ := primeFactorWeight_bounds small (fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
  obtain ⟨hl0,hl1,hlerr⟩ := primeFactorWeight_bounds large (fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
  rw [totientCutoff_eq_filter hn, totientRatio_eq_primeFactorWeight hn, hf, primeTail_eq_filter hn]
  change 0 ≤ primeFactorWeight small - primeFactorWeight small * primeFactorWeight large ∧
    primeFactorWeight small - primeFactorWeight small * primeFactorWeight large ≤ ∑ p ∈ large, (1 : ℝ)/p
  constructor
  · nlinarith only [mul_nonneg hs0 (sub_nonneg.mpr hl1)]
  · nlinarith only [hlerr, mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hl1)]

theorem totientCutoff_congr {Z n m : ℕ} (h : AgreesThrough Z n m) :
    totientCutoff Z n = totientCutoff Z m := by
  unfold totientCutoff
  apply congrArg primeFactorWeight
  ext p
  constructor
  · intro hh
    obtain ⟨hp,hd⟩ := mem_filter.mp hh
    have b := mem_Ioc.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨hp,(h p b.1 b.2).mp hd⟩
  · intro hh
    obtain ⟨hp,hd⟩ := mem_filter.mp hh
    have b := mem_Ioc.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨hp,(h p b.1 b.2).mpr hd⟩

theorem totientCutoff_periodic (Z : ℕ) : Function.Periodic (totientCutoff Z) Z.factorial := by
  intro n
  apply totientCutoff_congr
  intro d hd hZ
  exact (Nat.dvd_add_iff_left (Nat.dvd_factorial hd hZ)).symm

theorem totientCutoff_eq_ratio_of_supported {Z n : ℕ} (hn : 0 < n)
    (h : ∀ p ∈ n.primeFactors, p ≤ Z) : totientCutoff Z n = totientRatio n := by
  rw [totientRatio_eq_primeFactorWeight hn, totientCutoff_eq_filter hn, filter_eq_self.mpr h]

end A382837Density
