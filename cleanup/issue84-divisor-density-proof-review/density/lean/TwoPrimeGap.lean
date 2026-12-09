import TotientCutoff

/-! Separation for the totient-adjusted function when two distinct small primes divide the model integer. -/

namespace A382837Density

open Finset A071324 A071324.PrimeShell

private theorem alternating_tail_bounds (l : List ℕ) (hs : l.Pairwise (· ≤ ·))
    (q : ℕ) (hq : 0 < q) (hl : ∀ d ∈ l, q ≤ d) :
    0 ≤ alternatingReciprocals l ∧ alternatingReciprocals l ≤ 1/(q : ℝ) := by
  induction l generalizing q with
  | nil => simp [alternatingReciprocals]
  | cons a l ih =>
    have hqa := hl a (by simp)
    have ha := lt_of_lt_of_le hq hqa
    obtain ⟨h0,h1⟩ := ih (List.pairwise_cons.mp hs).2 a ha (List.pairwise_cons.mp hs).1
    have hle : (1 : ℝ)/a ≤ 1/q :=
      one_div_le_one_div_of_le (by exact_mod_cast hq) (by exact_mod_cast hqa)
    simp only [alternatingReciprocals]
    constructor <;> linarith

theorem normalized_minFac_lower {s : ℕ} (hs : 0 < s) :
    1 - 1/(s.minFac : ℝ) ≤ normalizedValue s := by
  unfold normalizedValue
  rw [normalized_eq_reciprocals hs]
  have hone : 1 ∈ s.divisors.sort := by simpa using (Nat.one_mem_divisors.mpr hs.ne')
  cases he : s.divisors.sort with
  | nil => simp [he] at hone
  | cons d ds =>
    have hsort : (d :: ds).Pairwise (· < ·) := by
      simpa only [he] using (Finset.sortedLT_sort s.divisors).pairwise
    have hm (k : ℕ) (hk : k ∈ d :: ds) : k ∈ s.divisors := by
      have h : k ∈ s.divisors.sort := he.symm ▸ hk
      simpa using h
    have hdpos := Nat.pos_of_mem_divisors (hm d (by simp))
    rw [he] at hone
    have hd : d = 1 := by
      rcases List.mem_cons.mp hone with h | h
      · exact h.symm
      · have key := (List.pairwise_cons.mp hsort).1 1 h
        omega
    subst d
    have ht := alternating_tail_bounds ds ((List.pairwise_cons.mp hsort).2.imp (fun h => h.le))
      s.minFac (Nat.minFac_pos s) (by
        intro k hk
        have hk2 := (List.pairwise_cons.mp hsort).1 k hk
        exact Nat.minFac_le_of_dvd hk2 (Nat.mem_divisors.mp (hm k (by simp [hk]))).1)
    simp only [alternatingReciprocals, Nat.cast_one, div_one]
    linarith only [ht.2]

theorem totientRatio_le_two_factors {s q r : ℕ} (hs : 0 < s) (hq : q.Prime) (hr : r.Prime)
    (hqr : q ≠ r) (hqs : q ∣ s) (hrs : r ∣ s) :
    totientRatio s ≤ (1 - (1 : ℝ)/q)*(1 - (1 : ℝ)/r) := by
  classical
  let pair : Finset ℕ := {q,r}
  let rest := s.primeFactors \ pair
  have hsub : pair ⊆ s.primeFactors := by
    intro p hp
    rcases (show p = q ∨ p = r by simpa [pair] using hp) with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hq,hqs,hs.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr,hrs,hs.ne'⟩
  have he : s.primeFactors = pair ∪ rest := by
    ext p
    simp only [rest,mem_sdiff,mem_union]
    by_cases hp : p ∈ pair
    · simp [hp,hsub hp]
    · simp [hp]
  have hd : Disjoint pair rest := by
    apply Finset.disjoint_left.mpr
    intro p hp hb
    exact (mem_sdiff.mp hb).2 hp
  have hpWeight : primeFactorWeight pair = (1-(1 : ℝ)/q)*(1-(1 : ℝ)/r) := by
    simp [pair,primeFactorWeight,hqr]
  obtain ⟨hpair0,_,_⟩ := primeFactorWeight_bounds pair (fun _ hp => Nat.prime_of_mem_primeFactors (hsub hp))
  obtain ⟨_,hrest1,_⟩ := primeFactorWeight_bounds rest (fun _ hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1)
  calc
    totientRatio s = primeFactorWeight (pair ∪ rest) := (totientRatio_eq_primeFactorWeight hs).trans (congrArg primeFactorWeight he)
    _ = primeFactorWeight pair * primeFactorWeight rest := prod_union hd
    _ ≤ primeFactorWeight pair * 1 := mul_le_mul_of_nonneg_left hrest1 hpair0
    _ = _ := by rw [mul_one,hpWeight]

theorem twoPrimeCoefficient {s a b R : ℕ} (hs : 0 < s) (ha : a.Prime) (hb : b.Prime)
    (hab : a < b) (hR : b ≤ R) (has : a ∣ s) (hbs : b ∣ s) :
    1/(2*(R : ℝ)) ≤ normalizedValue s - totientRatio s := by
  have hsa := Nat.le_of_dvd hs has
  have hs1 : s ≠ 1 := by have := ha.two_le; omega
  have hq := Nat.minFac_prime hs1
  have hqa : s.minFac ≤ a := Nat.minFac_le_of_dvd ha.two_le has
  have hqb : s.minFac ≠ b := by omega
  have hA := normalized_minFac_lower hs
  have hP := totientRatio_le_two_factors hs hq hb hqb (Nat.minFac_dvd s) hbs
  have hi : (1 : ℝ)/s.minFac ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq.two_le)
  have hr : (1 : ℝ)/R ≤ 1/b := one_div_le_one_div_of_le (by exact_mod_cast hb.pos) (by exact_mod_cast hR)
  have hc : 1/(2*(R : ℝ)) ≤ (1-1/(s.minFac : ℝ))*(1/(b : ℝ)) := by
    calc
      _ = ((1 : ℝ)/2)*(1/R) := by rw [div_mul_div_comm]; norm_num
      _ ≤ ((1 : ℝ)/2)*(1/b) := mul_le_mul_of_nonneg_left hr (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hi]) (by positivity)
  nlinarith only [hc,hA,hP]

theorem twoPrimeDeficitGap {s a b R p V : ℕ} (hs : 0 < s) (ha : a.Prime) (hb : b.Prime)
    (hab : a < b) (hR : b ≤ R) (has : a ∣ s) (hbs : b ∣ s)
    (hp : p.Prime) (hsp : s < p) (hpV : p ≤ V) :
    (1/(2*(R : ℝ)))/(V : ℝ) ≤ |deficit (s*p) - deficit s| := by
  calc
    _ ≤ (1/(2*(R : ℝ)))/(p : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hp.pos) (by exact_mod_cast hpV)
    _ ≤ (normalizedValue s - totientRatio s)/(p : ℝ) :=
      div_le_div_of_nonneg_right (twoPrimeCoefficient hs ha hb hab hR has hbs) (Nat.cast_nonneg _)
    _ ≤ _ := deficit_mul_prime_gap hs hp hsp

end A382837Density
