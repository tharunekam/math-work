import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! A harmonic measure estimate on intervals with positive Sidon surplus.
An order-p Singer ruler fits by p²−⌊p/2⌋+1. For p ≥ s ≥ 4 we use the
next ⌊p/s⌋ interval lengths. The prime bands are pairwise disjoint. -/

namespace W866.PrimeBands

open Finset
open scoped BigOperators

def band (s p : ℕ) : Finset ℕ :=
  Ioc (p^2-p/2) (p^2-p/2+p/s)

noncomputable def surplusWeight (h : ℕ → ℕ) (level : ℝ) (n : ℕ) : ℝ :=
  if Real.sqrt n + level ≤ (h n : ℝ) then 1/(n : ℝ) else 0

theorem weight_nonneg (h : ℕ → ℕ) (level : ℝ) (n : ℕ) : 0 ≤ surplusWeight h level n := by
  unfold surplusWeight
  split <;> positivity

theorem card_band (s p : ℕ) : (band s p).card = p/s := by simp [band]

private theorem end_le {s p : ℕ} (hs : 4 ≤ s) :
    p^2-p/2+p/s ≤ p^2 := by
  have hprod := Nat.div_mul_le_self p s
  have hsmall := Nat.mul_le_mul_left (p/s) (show 2 ≤ s by omega)
  have hdiv : p/s ≤ p/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (by omega)
  have qsq : p ≤ p^2 := by simpa only [pow_two] using Nat.le_mul_self p
  omega

private theorem before_band {p : ℕ} (hp : 0 < p) :
    (p-1)^2 ≤ p^2-p/2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have sq : t^2 + (t+1) ≤ (t+1)^2 := by nlinarith
  have hd := Nat.div_le_self (t+1) 2
  simp only [Nat.succ_sub_one]
  omega

theorem bands_disjoint {p q s : ℕ} (hs : 4 ≤ s) (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    Disjoint (band s p) (band s q) := by
  have ordered {a b : ℕ} (hab : a < b) (hb : 0 < b) :
      Disjoint (band s a) (band s b) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    have h1 := (mem_Ioc.mp hn).2.trans (end_le hs)
    have h2 := (before_band hb).trans_lt (mem_Ioc.mp hm).1
    have h3 : a^2 ≤ (b-1)^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered h hq
  · exact (ordered h hp).symm

/-- Every point in the chosen band has surplus at least 5/4−1/s. -/
theorem band_surplus {h : ℕ → ℕ} (mono : Monotone h) {p s n : ℕ}
    (hs : 4 ≤ s) (hp : s ≤ p) (seed : p+1 ≤ h (p^2-p/2+1)) (hn : n ∈ band s p) :
    Real.sqrt n + (5/4-1/(s : ℝ)) ≤ (h n : ℝ) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have sr : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hr : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have sp : (s : ℝ) ≤ p := by exact_mod_cast hp
  have sq : p/2 ≤ p^2 := (Nat.div_le_self p 2).trans (by
    simpa only [pow_two] using Nat.le_mul_self p)
  have ub : (n : ℝ) ≤ (p : ℝ)^2 - ((p/2 : ℕ) : ℝ) + ((p/s : ℕ) : ℝ) := by
    have bound : (n : ℝ) ≤ ((p^2-p/2+p/s : ℕ) : ℝ) := by exact_mod_cast hu
    simpa only [Nat.cast_add, Nat.cast_sub sq, Nat.cast_pow] using bound
  have half : (p : ℝ) ≤ 2*((p/2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show p ≤ 2*(p/2)+1 by omega)
  have divBound : ((p/s : ℕ) : ℝ) ≤ (p : ℝ)/s := by
    apply (le_div_iff₀ sr).2
    exact_mod_cast Nat.div_mul_le_self p s
  have pd : 1 ≤ (p : ℝ)/s := (le_div_iff₀ sr).2 (by simpa using sp)
  have nonneg : 0 ≤ (p : ℝ)-1/4+1/(s : ℝ) := by have := one_div_pos.mpr sr; linarith
  have squareBound : (n : ℝ) ≤ ((p : ℝ)-1/4+1/(s : ℝ))^2 := by
    simp only [div_eq_mul_inv] at divBound pd ⊢
    nlinarith [sq_nonneg (-(1:ℝ)/4+1/(s : ℝ))]
  have root := Real.sqrt_le_sqrt squareBound
  rw [Real.sqrt_sq nonneg] at root
  have gain : (p : ℝ)+1 ≤ h n := by
    exact_mod_cast (seed.trans (mono (show p^2-p/2+1 ≤ n by omega)))
  linarith

/-- The width of one band pays for a reciprocal-prime contribution. -/
theorem one_band_mass {h : ℕ → ℕ} (mono : Monotone h) {p s : ℕ}
    (hs : 4 ≤ s) (hp : s ≤ p) (seed : p+1 ≤ h (p^2-p/2+1)) :
    1/(p : ℝ) ≤ 2*s * ∑ n ∈ band s p, surplusWeight h (5/4-1/(s : ℝ)) n := by
  have sn : 0 < s := by omega
  have pn : 0 < p := by omega
  have pr : (0 : ℝ) < p := by exact_mod_cast pn
  have bs : 1 ≤ p/s := (Nat.le_div_iff_mul_le sn).2 (by simpa using hp)
  have rem := Nat.mod_lt p sn
  have euclid := Nat.mod_add_div p s
  have aux := Nat.mul_le_mul_left s bs
  have pb : p ≤ 2*(s*(p/s)) := by omega
  have pb' : (p : ℝ) ≤ 2*((s : ℝ)*((p/s : ℕ) : ℝ)) := by exact_mod_cast pb
  have sumLow : (p/s : ℕ) * (1/(p : ℝ)^2) ≤
      ∑ n ∈ band s p, surplusWeight h (5/4-1/(s : ℝ)) n := by
    calc
      _ = ∑ _n ∈ band s p, 1/(p : ℝ)^2 := by simp [card_band]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n hn
        have nb : 0 < n := (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1
        have up := (mem_Ioc.mp hn).2.trans (end_le hs)
        rw [surplusWeight, if_pos (band_surplus mono hs hp seed hn)]
        apply one_div_le_one_div_of_le (show (0 : ℝ) < n by exact_mod_cast nb)
        exact_mod_cast up
  calc
    1/(p : ℝ) ≤ (2*(s : ℝ))*(((p/s : ℕ) : ℝ)*(1/(p : ℝ)^2)) := by
      field_simp <;> nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left sumLow (by positivity)

/-- Physical interval lengths are counted once, even when many prime orders are used. -/
theorem finite_mass {h : ℕ → ℕ} (mono : Monotone h) {s : ℕ} (hs : 4 ≤ s)
    (seed : ∀ p : ℕ, p.Prime → p+1 ≤ h (p^2-p/2+1))
    (P : Finset Nat.Primes) (large : ∀ p ∈ P, s ≤ p.val) :
    (∑ p ∈ P, 1/(p.val : ℝ)) ≤ 2*s*∑ n ∈ P.biUnion (fun p => band s p.val),
      surplusWeight h (5/4-1/(s : ℝ)) n := by
  classical
  calc
    _ ≤ ∑ p ∈ P, (2*(s : ℝ))*∑ n ∈ band s p.val, surplusWeight h (5/4-1/(s : ℝ)) n :=
      sum_le_sum fun p hp => one_band_mass mono hs (large p hp) (seed p.val p.property)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_biUnion]
      intro p _ q _ ne
      exact bands_disjoint hs p.property.pos q.property.pos (fun eq => ne (Subtype.ext eq))


/-- The set of lengths with surplus at least 5/4−1/s has divergent reciprocal sum. -/
theorem not_summable_band_weight {h : ℕ → ℕ} (mono : Monotone h) (s : ℕ) (hs : 4 ≤ s)
    (seed : ∀ p : ℕ, p.Prime → p+1 ≤ h (p^2-p/2+1)) :
    ¬ Summable (surplusWeight h (5/4-1/(s : ℝ))) := by
  classical
  intro summable
  let w := surplusWeight h (5/4-1/(s : ℝ))
  apply Nat.Primes.not_summable_one_div
  apply Real.summable_of_sum_le (c := (s : ℝ) + 2*s * ∑' n, w n) (fun _ => by positivity)
  intro P
  let small := P.filter (fun p : Nat.Primes => p.val < s)
  let large := P.filter (fun p : Nat.Primes => s ≤ p.val)
  have cover : small ∪ large = P := by
    ext p
    simp only [small, large, mem_union, mem_filter]
    omega
  have dis : Disjoint small large := by
    apply disjoint_left.mpr
    intro p a b
    exact (not_lt_of_ge (mem_filter.mp b).2) (mem_filter.mp a).2
  have smallCard : small.card ≤ s := by
    calc
      _ = (small.image Subtype.val).card := (card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (range s).card := card_le_card (by
        intro n hn
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
        exact mem_range.mpr (mem_filter.mp hp).2)
      _ = s := card_range s
  have smallSum : (∑ p ∈ small, 1/(p.val : ℝ)) ≤ (s : ℝ) := by
    calc
      _ ≤ ∑ _p ∈ small, (1 : ℝ) := sum_le_sum (fun p _ => by
        apply (div_le_iff₀ (show 0 < (p.val : ℝ) by exact_mod_cast p.property.pos)).2
        simpa using (show (1 : ℝ) ≤ p.val by exact_mod_cast p.property.one_le))
      _ = (small.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast smallCard
  have hLarge := finite_mass mono hs seed large (fun p hp => (mem_filter.mp hp).2)
  have total : (∑ n ∈ large.biUnion (fun p => band s p.val), w n) ≤ ∑' n, w n :=
    summable.sum_le_tsum _ (fun n _ => weight_nonneg _ _ n)
  rw [← cover, sum_union dis]
  exact add_le_add smallSum (hLarge.trans (mul_le_mul_of_nonneg_left total (by positivity)))

private theorem weight_antitone (h : ℕ → ℕ) {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    surplusWeight h b n ≤ surplusWeight h a n := by
  by_cases hb : Real.sqrt n + b ≤ (h n : ℝ)
  · have ha : Real.sqrt n + a ≤ (h n : ℝ) := by linarith
    simp [surplusWeight, ha, hb]
  · rw [surplusWeight, if_neg hb]
    exact weight_nonneg _ _ _

/-- The conclusion holds at every real threshold strictly below 5/4. -/
theorem not_summable_below_five_fourths {h : ℕ → ℕ} (mono : Monotone h)
    (seed : ∀ p : ℕ, p.Prime → p+1 ≤ h (p^2-p/2+1))
    {level : ℝ} (hl : level < 5/4) : ¬ Summable (surplusWeight h level) := by
  let δ : ℝ := 5/4-level
  have hd : 0 < δ := sub_pos.mpr hl
  obtain ⟨s, bound⟩ := exists_nat_gt (max (4 : ℝ) (1/δ))
  have large : (4 : ℝ) < s := (le_max_left _ _).trans_lt bound
  have sn : 4 ≤ s := by exact_mod_cast large.le
  have sp : 0 < (s : ℝ) := by linarith
  have prod : 1 < (s : ℝ)*δ := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt bound)
  have inv : 1/(s : ℝ) < δ := (div_lt_iff₀ sp).2 (by simpa only [mul_comm] using prod)
  have lev : level ≤ 5/4-1/(s : ℝ) := by dsimp [δ] at inv; linarith
  intro summable
  exact not_summable_band_weight mono s sn seed <|
    summable.of_nonneg_of_le (fun n => weight_nonneg _ _ n) (weight_antitone h lev)

end W866.PrimeBands
