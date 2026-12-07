import Mathlib

/-!
The median question in OEIS A071324, posed by Shreyansh Jaiswal.
This file specifies the mathematical target. No proof of the target is declared.
-/

namespace A071324

/-- Subtract the alternating sum of the remaining list from the current divisor. -/
def alternatingDivisors : List ℕ → ℤ
  | [] => 0
  | d :: ds => (d : ℤ) - alternatingDivisors ds

/-- The divisors are in decreasing order, with the largest given positive sign. -/
def chi (n : ℕ) : ℤ :=
  alternatingDivisors (n.divisors.sort (fun x y : ℕ => x ≥ y))

/-- The fraction of positive integers through N whose normalized value is above c. -/
noncomputable def frequencyAbove (c : ℝ) (N : ℕ) : ℝ := by
  classical
  exact (((Finset.Icc 1 N).filter (fun n : ℕ => c < (chi n : ℝ) / (n : ℝ))).card : ℝ) /
    (N : ℝ)

/-- The qualitative existence question. A proof would be a term of this proposition. -/
def MedianConjecture : Prop :=
  ∃ c : ℝ, Filter.Tendsto (frequencyAbove c) Filter.atTop (nhds ((1 : ℝ) / 2))

end A071324

/- Source module: AlternatingDivisors.lean -/
section

namespace A071324

/-- Alternating sum of reciprocals in the given order, starting positive. -/
noncomputable def alternatingReciprocals : List ℕ → ℝ
  | [] => 0
  | d :: ds => 1 / (d : ℝ) - alternatingReciprocals ds

/-- Extension to all natural inputs of the alternating sum over divisors at most T. -/
noncomputable def cutoff (T n : ℕ) : ℝ :=
  alternatingReciprocals (((Finset.Icc 1 T).filter (fun d => d ∣ n)).sort)

theorem cutoff_congr {T n m : ℕ}
    (h : ∀ d, 0 < d → d ≤ T → (d ∣ n ↔ d ∣ m)) : cutoff T n = cutoff T m := by
  unfold cutoff
  apply congrArg (fun s : Finset ℕ => alternatingReciprocals (s.sort (fun a b : ℕ => a ≤ b)))
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hd, hm⟩
    exact ⟨hd, (h d hd.1 hd.2).mp hm⟩
  · rintro ⟨hd, hm⟩
    exact ⟨hd, (h d hd.1 hd.2).mpr hm⟩

theorem cutoff_periodic (T : ℕ) : Function.Periodic (cutoff T) T.factorial := by
  intro n
  apply cutoff_congr
  intro d hd hT
  exact (Nat.dvd_add_iff_left (Nat.dvd_factorial hd hT)).symm

private theorem fst_sorted_divisors (n : ℕ) :
    n.divisorsAntidiagonalList.map Prod.fst = n.divisors.sort := by
  apply Nat.sortedLT_map_fst_divisorsAntidiagonalList.eq_of_mem_iff
    (Finset.sortedLT_sort n.divisors)
  intro d
  rw [List.mem_map, Finset.mem_sort, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨x,y⟩, hp, hx⟩
    change x = d at hx
    subst d
    obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonalList.mp hp
    exact ⟨⟨y, he.symm⟩, hn⟩
  · rintro ⟨⟨c,hc⟩, hn⟩
    exact ⟨(d,c), Nat.mem_divisorsAntidiagonalList.mpr ⟨hc.symm,hn⟩, rfl⟩

private theorem snd_sorted_divisors (n : ℕ) :
    n.divisorsAntidiagonalList.map Prod.snd = n.divisors.sort (· ≥ ·) := by
  apply Nat.sortedGT_map_snd_divisorsAntidiagonalList.eq_of_mem_iff
    (Finset.sortedGT_sort n.divisors)
  intro d
  rw [List.mem_map, Finset.mem_sort, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨x,y⟩, hp, hy⟩
    change y = d at hy
    subst d
    obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonalList.mp hp
    exact ⟨⟨x, by simpa [Nat.mul_comm] using he.symm⟩,hn⟩
  · rintro ⟨⟨c,hc⟩, hn⟩
    exact ⟨(c,d), Nat.mem_divisorsAntidiagonalList.mpr
      ⟨by simpa [Nat.mul_comm] using hc.symm, hn⟩, rfl⟩

private theorem normalized_paired_list (n : ℕ) (hn : 0 < n) (l : List (ℕ × ℕ))
    (hl : ∀ p ∈ l, p.1 * p.2 = n) :
    (alternatingDivisors (l.map Prod.snd) : ℝ) / (n : ℝ) =
      alternatingReciprocals (l.map Prod.fst) := by
  induction l with
  | nil => simp [alternatingDivisors, alternatingReciprocals]
  | cons p l ih =>
    have hp := hl p (by simp)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hp' : p.1 ≠ 0 := by
      intro h
      rw [h, zero_mul] at hp
      omega
    have hpr : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hp'
    have product : (p.1 : ℝ) * (p.2 : ℝ) = (n : ℝ) := by exact_mod_cast hp
    have term : (p.2 : ℝ) / (n : ℝ) = 1 / (p.1 : ℝ) := by
      apply (div_eq_div_iff hn' hpr).mpr
      nlinarith
    have tail := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, alternatingDivisors, alternatingReciprocals,
      Int.cast_sub, Int.cast_natCast, sub_div]
    rw [term, tail]

/-- Division by n transforms the original decreasing-divisor sum into the
alternating reciprocal sum in increasing divisor order. -/
theorem normalized_eq_reciprocals {n : ℕ} (hn : 0 < n) :
    (chi n : ℝ) / (n : ℝ) = alternatingReciprocals n.divisors.sort := by
  unfold chi
  rw [← snd_sorted_divisors n, ← fst_sorted_divisors n]
  exact normalized_paired_list n hn _ fun _ h => (Nat.mem_divisorsAntidiagonalList.mp h).1

private theorem reciprocal_bounds (l : List ℕ) (hs : l.Pairwise (· ≤ ·))
    (t : ℕ) (ht : 0 < t) (hl : ∀ d ∈ l, t ≤ d) :
    0 ≤ alternatingReciprocals l ∧ alternatingReciprocals l ≤ 1 / (t : ℝ) := by
  induction l generalizing t with
  | nil => simp [alternatingReciprocals]
  | cons a l ih =>
    have hta := hl a (by simp)
    have ha : 0 < a := lt_of_lt_of_le ht hta
    obtain ⟨hnn,hup⟩ := ih (List.pairwise_cons.mp hs).2 a ha (List.pairwise_cons.mp hs).1
    have hab : 1 / (a : ℝ) ≤ 1 / (t : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast ht) (by exact_mod_cast hta)
    simp only [alternatingReciprocals]
    constructor <;> linarith

private theorem truncate_list_error (T : ℕ) (hT : 0 < T) (l : List ℕ)
    (hs : l.Pairwise (· ≤ ·)) :
    |alternatingReciprocals l -
      alternatingReciprocals (l.filter (fun d => decide (d ≤ T)))| ≤ 1 / (T : ℝ) := by
  induction l with
  | nil => simp [alternatingReciprocals]
  | cons a l ih =>
    by_cases ha : a ≤ T
    · have tail := ih (List.pairwise_cons.mp hs).2
      simp only [List.filter_cons, ha, decide_true, if_true, alternatingReciprocals]
      have hneg : (1 / (a : ℝ) - alternatingReciprocals l) -
          (1 / (a : ℝ) - alternatingReciprocals (l.filter (fun d => decide (d ≤ T)))) =
          -(alternatingReciprocals l -
            alternatingReciprocals (l.filter (fun d => decide (d ≤ T)))) := by ring
      rw [hneg, abs_neg]
      exact tail
    · have lower : ∀ d ∈ a :: l, T ≤ d := by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | h
        · omega
        · have hh := (List.pairwise_cons.mp hs).1 d h
          omega
      have gone : (a :: l).filter (fun d => decide (d ≤ T)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        have had : a ≤ d := by
          rcases List.mem_cons.mp hd with rfl | h
          · rfl
          · exact (List.pairwise_cons.mp hs).1 d h
        simp only [decide_eq_true_eq]
        omega
      obtain ⟨hnn,hup⟩ := reciprocal_bounds (a :: l) hs T hT lower
      rw [gone, alternatingReciprocals, sub_zero, abs_of_nonneg hnn]
      exact hup

private theorem cutoff_eq_filtered {n : ℕ} (hn : 0 < n) (T : ℕ) :
    cutoff T n =
      alternatingReciprocals (n.divisors.sort.filter (fun d => decide (d ≤ T))) := by
  unfold cutoff
  apply congrArg alternatingReciprocals
  apply (Finset.sortedLT_sort _).eq_of_mem_iff
  · exact ((Finset.sortedLT_sort n.divisors).pairwise.filter _).sortedLT
  · intro d
    simp only [Finset.mem_sort, Finset.mem_filter, Finset.mem_Icc, List.mem_filter,
      decide_eq_true_eq, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_,hT⟩, hd⟩
      exact ⟨⟨hd,hn.ne'⟩,hT⟩
    · rintro ⟨⟨hd,_⟩,hT⟩
      exact ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩),hT⟩,hd⟩

theorem cutoff_error {T n : ℕ} (hT : 0 < T) (hn : 0 < n) :
    |(chi n : ℝ) / (n : ℝ) - cutoff T n| ≤ 1 / (T : ℝ) := by
  rw [normalized_eq_reciprocals hn, cutoff_eq_filtered hn]
  exact truncate_list_error T hT _ (Finset.pairwise_sort _ _)

end A071324
namespace A071324

/-- The leading divisor 1 contributes one. All following reciprocals start at most at 1/2. -/
theorem normalized_bounds {n : ℕ} (hn : 0 < n) :
    1 / 2 ≤ (chi n : ℝ) / (n : ℝ) ∧ (chi n : ℝ) / (n : ℝ) ≤ 1 := by
  rw [normalized_eq_reciprocals hn]
  have hone : 1 ∈ n.divisors.sort := by
    simpa using (Nat.one_mem_divisors.mpr hn.ne')
  cases he : n.divisors.sort with
  | nil => simp [he] at hone
  | cons d ds =>
    have hsort : (d :: ds).Pairwise (· < ·) := by
      simpa only [he] using (Finset.sortedLT_sort n.divisors).pairwise
    have hdmem : d ∈ n.divisors := by
      have hh : d ∈ n.divisors.sort := by rw [he]; simp
      simpa using hh
    have hdpos := Nat.pos_of_mem_divisors hdmem
    rw [he] at hone
    have hd : d = 1 := by
      rcases List.mem_cons.mp hone with h | h
      · exact h.symm
      · have key := (List.pairwise_cons.mp hsort).1 1 h
        omega
    subst d
    have tail := reciprocal_bounds ds ((List.pairwise_cons.mp hsort).2.imp
      (fun h => le_of_lt h)) 2 (by decide) (by
        intro k hk
        have key := (List.pairwise_cons.mp hsort).1 k hk
        omega)
    simp only [alternatingReciprocals, Nat.cast_one, div_one]
    constructor <;> linarith [tail.1, tail.2]

private theorem sorted_divisors_mul_prime {s p : ℕ} (hs : 0 < s)
    (hp : p.Prime) (hsp : s < p) :
    (s*p).divisors.sort = s.divisors.sort ++ s.divisors.sort.map (p * ·) := by
  apply (Finset.sortedLT_sort _).eq_of_mem_iff
  · apply List.Pairwise.sortedLT
    apply List.pairwise_append.mpr
    have hsrt := (Finset.sortedLT_sort s.divisors).pairwise
    refine ⟨hsrt, List.pairwise_map.mpr (hsrt.imp (fun h =>
      Nat.mul_lt_mul_of_pos_left h hp.pos)), ?_⟩
    intro d hd e he
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
    have hd' : d ∈ s.divisors := by simpa using hd
    have hk' : k ∈ s.divisors := by simpa using hk
    have d_le := Nat.le_of_dvd hs (Nat.dvd_of_mem_divisors hd')
    have k_pos := Nat.pos_of_mem_divisors hk'
    have p_le : p ≤ p*k := by
      calc
        p = p*1 := (Nat.mul_one _).symm
        _ ≤ p*k := Nat.mul_le_mul_left _ k_pos
    omega
  · intro d
    simp only [Finset.mem_sort, List.mem_append, List.mem_map, Nat.mem_divisors]
    have pos : s*p ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hs hp.pos)
    constructor
    · rintro ⟨hd,_⟩
      by_cases pd : p ∣ d
      · right
        obtain ⟨k,rfl⟩ := pd
        have hk : k ∣ s := Nat.dvd_of_mul_dvd_mul_left hp.pos
          (by simpa only [Nat.mul_comm s p] using hd)
        exact ⟨k,⟨hk,hs.ne'⟩,rfl⟩
      · left
        exact ⟨(hp.coprime_iff_not_dvd.mpr pd).symm.dvd_of_dvd_mul_right hd,hs.ne'⟩
    · rintro (⟨hd,_⟩ | ⟨k,⟨hk,_⟩,rfl⟩)
      · exact ⟨dvd_mul_of_dvd_left hd _,pos⟩
      · exact ⟨by simpa only [Nat.mul_comm s p] using (Nat.mul_dvd_mul_left p hk),pos⟩

private theorem abs_alternating_append (l r : List ℕ) :
    |alternatingReciprocals (l ++ r) - alternatingReciprocals l| =
    |alternatingReciprocals r| := by
  induction l with
  | nil => simp [alternatingReciprocals]
  | cons d l ih =>
    change |(1/(d:ℝ) - alternatingReciprocals (l++r)) -
      (1/(d:ℝ) - alternatingReciprocals l)| = _
    have h : (1/(d:ℝ) - alternatingReciprocals (l++r)) -
        (1/(d:ℝ) - alternatingReciprocals l) =
        -(alternatingReciprocals (l++r) - alternatingReciprocals l) := by ring
    rw [h, abs_neg, ih]

private theorem alternating_scale (p : ℕ) (l : List ℕ) :
    alternatingReciprocals (l.map (p * ·)) = alternatingReciprocals l / (p:ℝ) := by
  induction l with
  | nil => simp [alternatingReciprocals]
  | cons d l ih =>
    simp [alternatingReciprocals, ih, sub_div, mul_comm]
    simp [div_eq_mul_inv, mul_comm]

/-- Adding a larger prime appends one ordered copy of the old divisor list. -/
theorem prime_mul_separation {s p : ℕ} (hs : 0 < s) (hp : p.Prime) (hsp : s < p) :
    |(chi (s*p) : ℝ) / ((s*p : ℕ) : ℝ) - (chi s : ℝ) / (s:ℝ)| =
      ((chi s : ℝ) / (s:ℝ)) / (p:ℝ) := by
  have hnn : 0 ≤ alternatingReciprocals s.divisors.sort := by
    rw [← normalized_eq_reciprocals hs]
    linarith [(normalized_bounds hs).1]
  rw [normalized_eq_reciprocals (Nat.mul_pos hs hp.pos), normalized_eq_reciprocals hs,
    sorted_divisors_mul_prime hs hp hsp, abs_alternating_append, alternating_scale,
    abs_of_nonneg (div_nonneg hnn (Nat.cast_nonneg _))]

end A071324


end

/- Source module: DensityMedian.lean -/
section

/-! Finite-frequency estimates for the median of a uniformly approximable sequence. -/

open Filter
open scoped Topology

namespace A071324.Density

noncomputable def tally (P : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter P).card

noncomputable def freq (P : ℕ → Prop) (N : ℕ) : ℝ :=
  (tally P N : ℝ) / (N : ℝ)

noncomputable def periodCount (P : ℕ → Prop) (q : ℕ) : ℕ := by
  classical
  exact ((Finset.range q).filter P).card

noncomputable def periodMean (P : ℕ → Prop) (q : ℕ) : ℝ :=
  (periodCount P q : ℝ) / (q : ℝ)

def SmallBands (f : ℕ → ℝ) : Prop :=
  ∀ t ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N in atTop, freq (fun n => |f n - t| < δ) N < ε

theorem freq_cover (P Q R : ℕ → Prop) (N : ℕ)
    (h : ∀ n, 0 < n → P n → Q n ∨ R n) :
    freq P N ≤ freq Q N + freq R N := by
  classical
  have hsub : (Finset.Icc 1 N).filter P ⊆
      (Finset.Icc 1 N).filter Q ∪ (Finset.Icc 1 N).filter R := by
    intro n hn
    obtain ⟨hn, hP⟩ := Finset.mem_filter.mp hn
    rcases h n (Finset.mem_Icc.mp hn).1 hP with hQ | hR
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hQ⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hR⟩)
  have hcard : tally P N ≤ tally Q N + tally R N :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  unfold freq
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg N)

theorem freq_disagreement (P Q R : ℕ → Prop) (N : ℕ)
    (hp : ∀ n, 0 < n → P n → Q n ∨ R n)
    (hq : ∀ n, 0 < n → Q n → P n ∨ R n) :
    |freq P N - freq Q N| ≤ freq R N := by
  have h1 := freq_cover P Q R N hp
  have h2 := freq_cover Q P R N hq
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tally_add_period {P : ℕ → Prop} {q : ℕ}
    (hp : Function.Periodic P q) (N : ℕ) :
    tally P (N + q) = tally P N + periodCount P q := by
  classical
  have hsplit : Finset.Icc 1 (N + q) =
      Finset.Icc 1 N ∪ Finset.Ico (N + 1) ((N + 1) + q) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  have hd : Disjoint ((Finset.Icc 1 N).filter P)
      ((Finset.Ico (N + 1) ((N + 1) + q)).filter P) := by
    refine Finset.disjoint_left.mpr ?_
    intro n hleft hright
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hleft).1).2
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hright).1).1
    omega
  unfold tally periodCount
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hd,
    Nat.filter_Ico_card_eq_of_periodic (N + 1) q P hp, Nat.count_eq_card_filter_range]

theorem tally_period_blocks {P : ℕ → Prop} {q : ℕ}
    (hp : Function.Periodic P q) (k : ℕ) :
    tally P (q * k) = k * periodCount P q := by
  induction k with
  | zero => simp [tally]
  | succ k ih => rw [Nat.mul_succ, tally_add_period hp, ih, Nat.succ_mul]

theorem tally_mono (P : ℕ → Prop) : Monotone (tally P) := by
  classical
  intro n m hnm
  unfold tally
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hk
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi.trans hnm⟩, hp⟩

theorem frequencyAbove_eq_freq (t : ℝ) :
    A071324.frequencyAbove t =
      freq (fun n => t < (A071324.chi n : ℝ) / (n : ℝ)) := by
  rfl

theorem abs_freq_sub_periodMean_le {P : ℕ → Prop} {q N : ℕ}
    (hq : 0 < q) (hN : 0 < N) (hp : Function.Periodic P q) :
    |freq P N - periodMean P q| ≤ (periodCount P q : ℝ) / (N : ℝ) := by
  let k := N / q
  let c := periodCount P q
  let v := tally P N
  have hd : q * k + N % q = N := Nat.div_add_mod N q
  have hrem := Nat.mod_lt N hq
  have hnlo : q * k ≤ N := by omega
  have hnhi : N ≤ q * (k + 1) := by rw [Nat.mul_succ]; omega
  have hvlo : k * c ≤ v := by
    calc k * c = tally P (q * k) := (tally_period_blocks hp k).symm
         _ ≤ v := tally_mono P hnlo
  have hvhi : v ≤ (k + 1) * c := by
    calc v ≤ tally P (q * (k + 1)) := tally_mono P hnhi
         _ = (k + 1) * c := tally_period_blocks hp (k + 1)
  have hr1 : (q : ℝ) * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnlo
  have hr2 : (N : ℝ) ≤ (q : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hnhi
  have hr3 : (k : ℝ) * (c : ℝ) ≤ (v : ℝ) := by exact_mod_cast hvlo
  have hr4 : (v : ℝ) ≤ ((k : ℝ) + 1) * (c : ℝ) := by exact_mod_cast hvhi
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hN
  have habs : |(v : ℝ) * q - (N : ℝ) * c| ≤ (c : ℝ) * q := by
    apply abs_le.mpr
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right hr2 hc0,
                       mul_le_mul_of_nonneg_right hr3 hq0.le]
    · nlinarith only [mul_le_mul_of_nonneg_right hr1 hc0,
                       mul_le_mul_of_nonneg_right hr4 hq0.le]
  change |(v : ℝ) / N - (c : ℝ) / q| ≤ (c : ℝ) / N
  have hsplit : (v : ℝ) / N - (c : ℝ) / q =
      ((v : ℝ) * q - (N : ℝ) * c) / ((N : ℝ) * q) := by
    field_simp [hn0.ne', hq0.ne'] <;> ring
  rw [hsplit, abs_div, abs_of_pos (mul_pos hn0 hq0)]
  calc
    _ ≤ ((c : ℝ) * q) / ((N : ℝ) * q) :=
      div_le_div_of_nonneg_right habs (mul_pos hn0 hq0).le
    _ = _ := by field_simp [hn0.ne', hq0.ne'] <;> ring

theorem tendsto_freq_periodic {P : ℕ → Prop} {q : ℕ}
    (hq : 0 < q) (hp : Function.Periodic P q) :
    Tendsto (freq P) atTop (𝓝 (periodMean P q)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall := Metric.tendsto_nhds.mp
    (tendsto_const_div_atTop_nhds_zero_nat (periodCount P q : ℝ)) ε hε
  filter_upwards [eventually_gt_atTop (0 : ℕ), hsmall] with N hN hs
  rw [Real.dist_eq]
  have hu := abs_freq_sub_periodMean_le hq hN hp
  have hnon : 0 ≤ (periodCount P q : ℝ) / (N : ℝ) := by positivity
  have he : (periodCount P q : ℝ) / (N : ℝ) < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnon] using hs
  exact lt_of_le_of_lt hu he

/-- Approximation on the positive integers; the periodic functions extend to all naturals. -/
def PeriodicApprox (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, 0 < q ∧ ∃ g : ℕ → ℝ,
    Function.Periodic g q ∧ ∀ n, 0 < n → |f n - g n| < ε

theorem threshold_approx_bound (f g : ℕ → ℝ) (t δ : ℝ) (hδ : 0 < δ)
    (hclose : ∀ n, 0 < n → |f n - g n| < δ) (N : ℕ) :
    |freq (fun n => t < f n) N - freq (fun n => t < g n) N| ≤
      freq (fun n => |f n - t| < δ) N := by
  apply freq_disagreement
  · intro n hn hf
    by_cases hg : t < g n
    · exact Or.inl hg
    · right
      have hc := abs_lt.mp (hclose n hn)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro n hn hg
    by_cases hf : t < f n
    · exact Or.inl hf
    · right
      have hc := abs_lt.mp (hclose n hn)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem threshold_change_bound (f : ℕ → ℝ) (u t δ : ℝ) (hδ : 0 < δ)
    (hnear : |u - t| < δ) (N : ℕ) :
    |freq (fun n => u < f n) N - freq (fun n => t < f n) N| ≤
      freq (fun n => |f n - t| < δ) N := by
  have hud := abs_lt.mp hnear
  apply freq_disagreement
  · intro n _ hu
    by_cases ht : t < f n
    · exact Or.inl ht
    · exact Or.inr (abs_lt.mpr ⟨by linarith, by linarith⟩)
  · intro n _ ht
    by_cases hu : u < f n
    · exact Or.inl hu
    · exact Or.inr (abs_lt.mpr ⟨by linarith, by linarith⟩)

theorem tail_has_density (f : ℕ → ℝ) (ha : PeriodicApprox f) (hb : SmallBands f) (t : ℝ) :
    ∃ d : ℝ, Tendsto (freq (fun n => t < f n)) atTop (𝓝 d) := by
  have hc : CauchySeq (freq (fun n => t < f n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hband⟩ := hb t (ε / 4) (by positivity)
    obtain ⟨q, hq, g, hg, hclose⟩ := ha δ hδ
    let P : ℕ → Prop := fun n => t < g n
    have hP : Function.Periodic P q := by intro n; change (t < g (n + q)) = (t < g n); rw [hg n]
    have hmean := Metric.tendsto_nhds.mp (tendsto_freq_periodic hq hP) (ε / 4) (by positivity)
    have hnear : ∀ᶠ N in atTop,
        |freq (fun n => t < f n) N - periodMean P q| < ε / 2 := by
      filter_upwards [hband, hmean] with N hbN hmN
      rw [Real.dist_eq] at hmN
      have hN := abs_le.mp (threshold_approx_bound f g t δ hδ hclose N)
      change |freq (fun n => t < g n) N - periodMean P q| < ε / 4 at hmN
      have hm := abs_lt.mp hmN
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
    refine ⟨N, ?_⟩
    intro m hm n hn
    have h1 := abs_lt.mp (hN m hm)
    have h2 := abs_lt.mp (hN n hn)
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact ⟨_, hc.tendsto_limUnder⟩

theorem exists_continuous_tail (f : ℕ → ℝ) (ha : PeriodicApprox f) (hb : SmallBands f) :
    ∃ F : ℝ → ℝ, Continuous F ∧
      ∀ t : ℝ, Tendsto (freq (fun n => t < f n)) atTop (𝓝 (F t)) := by
  choose F hF using tail_has_density f ha hb
  refine ⟨F, continuous_iff_continuousAt.mpr ?_, hF⟩
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hband⟩ := hb t (ε / 2) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro u hu
  rw [Real.dist_eq] at hu ⊢
  have hh : Tendsto (fun N => |freq (fun n => u < f n) N - freq (fun n => t < f n) N|)
      atTop (𝓝 |F u - F t|) := ((hF u).sub (hF t)).abs
  have hle : |F u - F t| ≤ ε / 2 := by
    apply le_of_tendsto hh
    filter_upwards [hband] with N hN
    exact (threshold_change_bound f u t δ hδ hu N).trans hN.le
  linarith

theorem freq_eq_one_of_all {P : ℕ → Prop} (h : ∀ n, 0 < n → P n) {N : ℕ} (hN : 0 < N) :
    freq P N = 1 := by
  classical
  unfold freq tally
  rw [Finset.filter_eq_self.mpr (fun n hn => h n (Finset.mem_Icc.mp hn).1)]
  simp [Nat.card_Icc, hN.ne']

theorem freq_eq_zero_of_none {P : ℕ → Prop} (h : ∀ n, 0 < n → ¬P n) (N : ℕ) :
    freq P N = 0 := by
  classical
  unfold freq tally
  have hset : (Finset.Icc 1 N).filter P = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hn, hp⟩ := Finset.mem_filter.mp hn
    exact h n (Finset.mem_Icc.mp hn).1 hp
  simp [hset]

theorem median_of_periodicApprox_smallBands (f : ℕ → ℝ)
    (ha : PeriodicApprox f) (hb : SmallBands f)
    (a b : ℝ) (hab : a ≤ b) (hbound : ∀ n, 0 < n → a ≤ f n ∧ f n ≤ b) :
    ∃ t : ℝ, Tendsto (freq (fun n => t < f n)) atTop (𝓝 ((1 : ℝ) / 2)) := by
  obtain ⟨F, hcont, hF⟩ := exists_continuous_tail f ha hb
  have hlo : F (a - 1) = 1 := by
    apply tendsto_nhds_unique (hF (a - 1))
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (freq_eq_one_of_all (fun n hn => by have := (hbound n hn).1; linarith) hN).symm
  have hhi : F (b + 1) = 0 := by
    apply tendsto_nhds_unique (hF (b + 1))
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
    exact .of_forall (fun N => (freq_eq_zero_of_none
      (fun n hn => by have := (hbound n hn).2; exact not_lt.mpr (by linarith)) N).symm)
  have hmid : (1 / 2 : ℝ) ∈ Set.Icc (F (b + 1)) (F (a - 1)) := by
    rw [hlo, hhi]
    constructor <;> norm_num
  obtain ⟨t, ht, hval⟩ := intermediate_value_Icc' (by linarith : a - 1 ≤ b + 1)
    hcont.continuousOn hmid
  exact ⟨t, hval ▸ hF t⟩

end A071324.Density

end

/- Source module: BandRemoval.lean -/
section

/-! A finite-density argument that turns a uniformly positive exclusion on large bands
into vanishing upper frequency at every level. -/

open Filter
open scoped Topology

namespace A071324.Density

theorem freq_mono_positive {P Q : ℕ → Prop}
    (h : ∀ n, 0 < n → P n → Q n) (N : ℕ) : freq P N ≤ freq Q N := by
  classical
  have hc : tally P N ≤ tally Q N := by
    unfold tally
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn, hP⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hn, h n (Finset.mem_Icc.mp hn).1 hP⟩
  unfold freq
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

theorem freq_add_disjoint_le {P Q R : ℕ → Prop}
    (hp : ∀ n, 0 < n → P n → R n) (hq : ∀ n, 0 < n → Q n → R n)
    (hd : ∀ n, 0 < n → P n → Q n → False) (N : ℕ) :
    freq P N + freq Q N ≤ freq R N := by
  classical
  let s : Finset ℕ := Finset.Icc 1 N
  have hdisj : Disjoint (s.filter P) (s.filter Q) := by
    apply Finset.disjoint_left.mpr
    intro n hP hQ
    obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hP
    exact hd n (Finset.mem_Icc.mp hs).1 hn (Finset.mem_filter.mp hQ).2
  have hsub : s.filter P ∪ s.filter Q ⊆ s.filter R := by
    intro n hn
    rcases Finset.mem_union.mp hn with hP | hQ
    · obtain ⟨hs, hm⟩ := Finset.mem_filter.mp hP
      exact Finset.mem_filter.mpr ⟨hs, hp n (Finset.mem_Icc.mp hs).1 hm⟩
    · obtain ⟨hs, hm⟩ := Finset.mem_filter.mp hQ
      exact Finset.mem_filter.mpr ⟨hs, hq n (Finset.mem_Icc.mp hs).1 hm⟩
  have hc : tally P N + tally Q N ≤ tally R N := by
    change (s.filter P).card + (s.filter Q).card ≤ (s.filter R).card
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  unfold freq
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

private theorem exists_below_of_fixed_drop (d : ℕ → ℝ) (ε c : ℝ) (hc : 0 < c)
    (step : ∀ i, ε ≤ d i → ∃ j, d j ≤ d i - c) : ∃ i, d i < ε := by
  by_contra! hall
  have steps : ∀ m : ℕ, ∃ i, d i ≤ d 0 - (m : ℝ) * c := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, hj⟩ := step i (hall i)
      refine ⟨j, ?_⟩
      push_cast
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((d 0 - ε) / c)
  have hm' := (div_lt_iff₀ hc).mp hm
  obtain ⟨i, hi⟩ := steps m
  linarith [hall i]

/-- Every sufficiently large candidate band has a quantifiably sized subfamily away
from the level t. The size bound c is uniform in i; the gap δ may depend on i. -/
def BandExclusion (f : ℕ → ℝ) (B : ℝ → ℕ → ℕ → Prop) (d : ℝ → ℕ → ℝ) : Prop :=
  ∀ t ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ i : ℕ, ε ≤ d t i →
    ∃ (E : ℕ → Prop) (e δ : ℝ), c ≤ e ∧ 0 < δ ∧
      Tendsto (freq E) atTop (𝓝 e) ∧
      ∀ n, 0 < n → E n → B t i n ∧ δ ≤ |f n - t|

theorem smallBands_of_bandExclusion
    (f : ℕ → ℝ) (B : ℝ → ℕ → ℕ → Prop) (d : ℝ → ℕ → ℝ)
    (hd : ∀ t i, Tendsto (freq (B t i)) atTop (𝓝 (d t i)))
    (hinner : ∀ t i, ∃ δ : ℝ, 0 < δ ∧ ∀ n, 0 < n → |f n - t| < δ → B t i n)
    (houter : ∀ t (δ : ℝ), 0 < δ → ∃ i, ∀ n, 0 < n → B t i n → |f n - t| < δ)
    (hx : BandExclusion f B d) : SmallBands f := by
  intro t ε hε
  obtain ⟨c, hc, hremove⟩ := hx t ε hε
  have hstep : ∀ i, ε ≤ d t i → ∃ j, d t j ≤ d t i - c := by
    intro i hi
    obtain ⟨E, e, δ, hce, hδ, hE, hsep⟩ := hremove i hi
    obtain ⟨ρ, hρ, hin⟩ := hinner t i
    obtain ⟨j, hj⟩ := houter t (min δ ρ) (lt_min hδ hρ)
    have h1 : ∀ n, 0 < n → B t j n → B t i n := by
      intro n hn hB
      exact hin n hn ((hj n hn hB).trans_le (min_le_right _ _))
    have h2 : ∀ n, 0 < n → B t j n → E n → False := by
      intro n hn hB hEn
      exact (not_lt_of_ge (hsep n hn hEn).2) ((hj n hn hB).trans_le (min_le_left _ _))
    have hlim : Tendsto
        (fun N => freq (B t j) N + freq E N - freq (B t i) N)
        atTop (𝓝 (d t j + e - d t i)) := ((hd t j).add hE).sub (hd t i)
    have hle : d t j + e - d t i ≤ 0 := by
      apply le_of_tendsto hlim
      exact .of_forall (fun N => sub_nonpos.mpr (freq_add_disjoint_le h1
        (fun n hn hEn => (hsep n hn hEn).1) h2 N))
    exact ⟨j, by linarith⟩
  obtain ⟨i, hi⟩ := exists_below_of_fixed_drop (d t) ε c hc hstep
  obtain ⟨δ, hδ, hin⟩ := hinner t i
  refine ⟨δ, hδ, ?_⟩
  have hev := Metric.tendsto_nhds.mp (hd t i) (ε - d t i) (by linarith)
  filter_upwards [hev] with N hN
  rw [Real.dist_eq] at hN
  have hlt := (abs_lt.mp hN).2
  exact (freq_mono_positive hin N).trans_lt (by linarith)

def cutoffBand (g : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (t : ℝ) (i n : ℕ) : Prop :=
  |g i n - t| ≤ 2 * r i

/-- For a concrete arithmetic application, prove uniform approximation and the finite
shell exclusion. No assumption about the distribution of the limiting values is used. -/
theorem smallBands_of_periodic_cutoff_exclusion
    (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (q : ℕ → ℕ)
    (hr : ∀ i, 0 < r i) (hrlim : Tendsto r atTop (𝓝 0)) (hq : ∀ i, 0 < q i)
    (hper : ∀ i, Function.Periodic (g i) (q i))
    (hclose : ∀ i n, 0 < n → |f n - g i n| ≤ r i)
    (hx : BandExclusion f (cutoffBand g r)
      (fun t i => periodMean (cutoffBand g r t i) (q i))) : SmallBands f := by
  refine smallBands_of_bandExclusion f (cutoffBand g r)
    (fun t i => periodMean (cutoffBand g r t i) (q i)) ?_ ?_ ?_ hx
  · intro t i
    apply tendsto_freq_periodic (hq i)
    intro n
    simp only [cutoffBand, hper i n]
  · intro t i
    refine ⟨r i, hr i, ?_⟩
    intro n hn hf
    have h1 := (abs_le.mp (hclose i n hn)).1
    have h2 := (abs_le.mp (hclose i n hn)).2
    have h3 := (abs_lt.mp hf).1
    have h4 := (abs_lt.mp hf).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro t δ hδ
    have hsmall := Metric.tendsto_nhds.mp hrlim (δ / 4) (by positivity)
    obtain ⟨i, hi⟩ := eventually_atTop.mp hsmall
    have hi' := hi i le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr i)] at hi'
    refine ⟨i, ?_⟩
    intro n hn hB
    have h1 := (abs_le.mp (hclose i n hn)).1
    have h2 := (abs_le.mp (hclose i n hn)).2
    have h3 := (abs_le.mp hB).1
    have h4 := (abs_le.mp hB).2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

end A071324.Density

end

/- Source module: FiniteBandCells.lean -/
section

/-! Aggregation of finitely many disjoint good cells and their excluded subcells. -/

open Filter
open scoped Topology BigOperators

namespace A071324.Density

def finiteUnion {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop) (n : ℕ) : Prop :=
  ∃ i ∈ s, P i n

def DisjointOnPos {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ n, 0 < n → P i n → P j n → False

theorem freq_congr_positive {P Q : ℕ → Prop} (h : ∀ n, 0 < n → (P n ↔ Q n)) (N : ℕ) :
    freq P N = freq Q N := le_antisymm
  (freq_mono_positive (fun n hn => (h n hn).mp) N)
  (freq_mono_positive (fun n hn => (h n hn).mpr) N)

theorem freq_or_eq_add {P Q : ℕ → Prop} (h : ∀ n, 0 < n → P n → Q n → False) (N : ℕ) :
    freq (fun n => P n ∨ Q n) N = freq P N + freq Q N := by
  apply le_antisymm
  · exact freq_cover _ _ _ N (fun _ _ hPQ => hPQ)
  · exact freq_add_disjoint_le (fun _ _ => Or.inl) (fun _ _ => Or.inr) h N

theorem freq_finiteUnion {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop)
    (hdis : DisjointOnPos s P) (N : ℕ) :
    freq (finiteUnion s P) N = ∑ i ∈ s, freq (P i) N := by
  classical
  revert hdis
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    apply freq_eq_zero_of_none
    rintro n _ ⟨i, hi, _⟩
    exact Finset.notMem_empty i hi
  | @insert a s ha ih =>
    intro hd
    have hin (j : ι) (hj : j ∈ s) : j ∈ insert a s := Finset.mem_insert_of_mem hj
    have hs : DisjointOnPos s P :=
      fun i hi j hj hij n hn hI hJ => hd i (hin i hi) j (hin j hj) hij n hn hI hJ
    have hd' : ∀ n, 0 < n → P a n → finiteUnion s P n → False := by
      rintro n hn hA ⟨j, hj, hJ⟩
      have haj : a ≠ j := by rintro rfl; exact ha hj
      exact hd a (Finset.mem_insert_self _ _) j (hin j hj) haj n hn hA hJ
    have heq : freq (finiteUnion (insert a s) P) N =
        freq (fun n => P a n ∨ finiteUnion s P n) N := by
      apply freq_congr_positive
      intro n _
      constructor
      · rintro ⟨j, hj, hJ⟩
        rcases Finset.mem_insert.mp hj with he | hm
        · exact Or.inl (he ▸ hJ)
        · exact Or.inr ⟨j, hm, hJ⟩
      · rintro (hA | ⟨j, hj, hJ⟩)
        · exact ⟨a, Finset.mem_insert_self _ _, hA⟩
        · exact ⟨j, hin j hj, hJ⟩
    rw [heq, freq_or_eq_add hd', ih hs, Finset.sum_insert ha]

theorem tendsto_freq_finiteUnion {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop)
    (d : ι → ℝ) (hdis : DisjointOnPos s P)
    (hd : ∀ i ∈ s, Tendsto (freq (P i)) atTop (𝓝 (d i))) :
    Tendsto (freq (finiteUnion s P)) atTop (𝓝 (∑ i ∈ s, d i)) := by
  classical
  have hsum : Tendsto (fun N => ∑ i ∈ s, freq (P i) N) atTop (𝓝 (∑ i ∈ s, d i)) := by
    exact tendsto_finset_sum s hd
  apply hsum.congr'
  exact .of_forall (fun N => (freq_finiteUnion s P hdis N).symm)

/-- A pointwise covering by the good cells and a bounded exceptional set controls the
total good density. This takes an eventual bound on the exceptional frequency and does
not require that its natural density exist. -/
theorem sum_cell_density_ge_of_bad_bound {ι : Type*} (s : Finset ι)
    (G : ι → ℕ → Prop) (g : ι → ℝ) (B Bad : ℕ → Prop) (d b : ℝ)
    (hdis : DisjointOnPos s G) (hg : ∀ j ∈ s, Tendsto (freq (G j)) atTop (𝓝 (g j)))
    (hd : Tendsto (freq B) atTop (𝓝 d)) (hbad : ∀ᶠ N in atTop, freq Bad N ≤ b)
    (hcover : ∀ n, 0 < n → B n → finiteUnion s G n ∨ Bad n) :
    d - b ≤ ∑ j ∈ s, g j := by
  have hlim : Tendsto (fun N => freq B N - freq (finiteUnion s G) N) atTop
      (𝓝 (d - ∑ j ∈ s, g j)) := hd.sub (tendsto_freq_finiteUnion s G g hdis hg)
  have hle : d - ∑ j ∈ s, g j ≤ b := by
    apply le_of_tendsto hlim
    filter_upwards [hbad] with N hN
    have h := freq_cover B (finiteUnion s G) Bad N hcover
    linarith
  linarith

/-- A family of exact local CRT density calculations can be assembled without a
probability space. Cell indices are the small-prime parts S in the intended application. -/
theorem bandExclusion_of_finite_cells
    (f : ℕ → ℝ) (B : ℝ → ℕ → ℕ → Prop) (d : ℝ → ℕ → ℝ)
    (hcells : ∀ t ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∀ i : ℕ, ε ≤ d t i →
      ∃ (s : Finset ℕ) (G E : ℕ → ℕ → Prop) (g e : ℕ → ℝ) (δ : ℝ),
        0 < δ ∧ ε / 2 ≤ (∑ j ∈ s, g j) ∧ DisjointOnPos s G ∧
        (∀ j ∈ s, Tendsto (freq (G j)) atTop (𝓝 (g j))) ∧
        (∀ j ∈ s, Tendsto (freq (E j)) atTop (𝓝 (e j))) ∧
        (∀ j ∈ s, κ * g j ≤ e j) ∧
        (∀ j ∈ s, ∀ n, 0 < n → G j n → B t i n) ∧
        (∀ j ∈ s, ∀ n, 0 < n → E j n → G j n ∧ δ ≤ |f n - t|)) :
    BandExclusion f B d := by
  intro t ε hε
  obtain ⟨κ, hκ, hrow⟩ := hcells t ε hε
  refine ⟨κ * (ε / 2), by positivity, ?_⟩
  intro i hi
  obtain ⟨s, G, E, g, e, δ, hδ, hmass, hdis, _hg, he, hfrac, hG, hE⟩ :=
    hrow i hi
  have hdisE : DisjointOnPos s E := by
    intro u hu v hv huv n hn hU hV
    exact hdis u hu v hv huv n hn (hE u hu n hn hU).1 (hE v hv n hn hV).1
  refine ⟨finiteUnion s E, ∑ j ∈ s, e j, δ, ?_, hδ,
    tendsto_freq_finiteUnion s E e hdisE he, ?_⟩
  · calc
      κ * (ε / 2) ≤ κ * (∑ j ∈ s, g j) := mul_le_mul_of_nonneg_left hmass hκ.le
      _ = ∑ j ∈ s, κ * g j := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ s, e j := Finset.sum_le_sum hfrac
  · rintro n hn ⟨j, hj, hJ⟩
    obtain ⟨hGood, hsep⟩ := hE j hj n hn hJ
    exact ⟨hG j hj n hn hGood, hsep⟩

end A071324.Density

end

/- Source module: PrimeShell.lean -/
section

/-! Finite intervals of primes for the natural-density questions about the
alternating divisor sum. The upper endpoint is included. -/

namespace A071324.PrimeShell

open Finset

def primesBetween (U V : ℕ) : Finset ℕ :=
  (Ioc U V).filter Nat.Prime

noncomputable def reciprocalMass (U V : ℕ) : ℝ :=
  ∑ p ∈ primesBetween U V, (1 : ℝ) / p

theorem primesBetween_eq_sdiff (U V : ℕ) :
    primesBetween U V = (V + 1).primesBelow \ (U + 1).primesBelow := by
  ext p
  simp only [primesBetween, mem_filter, mem_Ioc, mem_sdiff, Nat.primesBelow, mem_range]
  constructor
  · rintro ⟨⟨hl, hr⟩, hp⟩
    exact ⟨⟨by omega, hp⟩, fun hn => by omega⟩
  · rintro ⟨⟨hr, hp⟩, hn⟩
    refine ⟨⟨?_, by omega⟩, hp⟩
    by_contra! h
    exact hn ⟨by omega, hp⟩

theorem exists_half_le_reciprocalMass (U : ℕ) :
    ∃ V : ℕ, (1 : ℝ) / 2 ≤ reciprocalMass U V := by
  refine ⟨4 ^ ((U + 1).primesBelow.card + 1), ?_⟩
  rw [reciprocalMass, primesBetween_eq_sdiff]
  exact one_half_le_sum_primes_ge_one_div (U + 1)

theorem reciprocalMass_eq_zero_of_le {U V : ℕ} (h : V ≤ U) :
    reciprocalMass U V = 0 := by
  have he : primesBetween U V = ∅ := by
    ext p
    simp only [primesBetween, mem_filter, mem_Ioc, notMem_empty, iff_false]
    omega
  simp [reciprocalMass, he]

theorem reciprocalMass_succ_le (U V : ℕ) :
    reciprocalMass U (V + 1) ≤ (1 : ℝ) / (V + 1 : ℕ) + reciprocalMass U V := by
  have hsub : primesBetween U (V + 1) ⊆ insert (V + 1) (primesBetween U V) := by
    intro p hp
    obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hmem
    by_cases he : p = V + 1
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, by omega⟩, hprime⟩))
  have hnot : V + 1 ∉ primesBetween U V := by
    simp [primesBetween]
  unfold reciprocalMass
  calc
    _ ≤ ∑ p ∈ insert (V + 1) (primesBetween U V), (1 : ℝ) / p :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = _ := sum_insert hnot

theorem exists_reciprocalMass_cutoff (U : ℕ) (hU : 1 ≤ U) :
    ∃ V : ℕ, U < V ∧ (1 : ℝ) / 2 ≤ reciprocalMass U V ∧ reciprocalMass U V ≤ 1 := by
  classical
  let h := exists_half_le_reciprocalMass U
  let V := Nat.find h
  have hV : (1 : ℝ) / 2 ≤ reciprocalMass U V := Nat.find_spec h
  have hUV : U < V := by
    by_contra! hle
    rw [reciprocalMass_eq_zero_of_le hle] at hV
    norm_num at hV
  refine ⟨V, hUV, hV, ?_⟩
  have hlt : V - 1 < Nat.find h := by change V - 1 < V; omega
  have hprev : reciprocalMass U (V - 1) < (1 : ℝ) / 2 :=
    lt_of_not_ge (Nat.find_min h hlt)
  have hstep := reciprocalMass_succ_le U (V - 1)
  have heq : V - 1 + 1 = V := by omega
  rw [heq] at hstep
  have htwo : (2 : ℝ) ≤ (V : ℝ) := by
    exact_mod_cast (show 2 ≤ V by omega)
  have hone : (1 : ℝ) / (V : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) htwo
  linarith

end A071324.PrimeShell

end

/- Source module: PrimeLogBound.lean -/
section

/-! Logarithmic bounds for the part of a positive integer supported on small primes. -/

namespace A071324.PrimeShell

open Finset

private theorem div_le_factorization_factorial (N : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    N / p ≤ N.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
  have hone : 1 ∈ Ico 1 (Nat.log p N + 2) := mem_Ico.mpr ⟨le_rfl, by omega⟩
  simpa only [pow_one] using
    (single_le_sum (f := fun j : ℕ => N / p ^ j) (fun _ _ => Nat.zero_le _) hone)

private theorem cast_div_le_twice_factorization (N : ℕ) {p : ℕ} (hp : Nat.Prime p)
    (hpn : p ≤ N) : (N : ℝ) / p ≤ 2 * (N.factorial.factorization p : ℝ) := by
  have hq : 1 ≤ N / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hpn)
  have hqp : p ≤ p * (N / p) := by simpa using Nat.mul_le_mul_left p hq
  have hrem := Nat.mod_lt N hp.pos
  have hsplit := Nat.mod_add_div N p
  have hdouble : N ≤ 2 * (N / p) * p := by nlinarith
  have hnat : N ≤ 2 * N.factorial.factorization p * p :=
    hdouble.trans (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (div_le_factorization_factorial N hp)))
  apply (div_le_iff₀ (show 0 < (p : ℝ) by exact_mod_cast hp.pos)).mpr
  exact_mod_cast hnat

theorem prime_log_div_sum_le (N : ℕ) (hN : 2 ≤ N) :
    (∑ p ∈ primesBetween 0 N, Real.log (p : ℝ) / p) ≤ 2 * Real.log (N : ℝ) := by
  classical
  let v (p : ℕ) : ℝ := (N.factorial.factorization p : ℝ) * Real.log (p : ℝ)
  have hfac : (∑ p ∈ primesBetween 0 N, v p) ≤ Real.log (N.factorial : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization]
    change (∑ p ∈ primesBetween 0 N, v p) ≤ ∑ p ∈ N.factorial.primeFactors, v p
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr
        ⟨hprime, Nat.dvd_factorial hprime.pos (mem_Ioc.mp hmem).2, N.factorial_ne_zero⟩
    · intro p hp _
      have hprime := Nat.prime_of_mem_primeFactors hp
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hprime.one_le))
  have hsum : (N : ℝ) * (∑ p ∈ primesBetween 0 N, Real.log (p : ℝ) / p) ≤
      2 * ∑ p ∈ primesBetween 0 N, v p := by
    simp only [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
    have hfloor := cast_div_le_twice_factorization N hprime (mem_Ioc.mp hmem).2
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    calc
      (N : ℝ) * (Real.log (p : ℝ) / p) = ((N : ℝ) / p) * Real.log (p : ℝ) := by ring
      _ ≤ (2 * (N.factorial.factorization p : ℝ)) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right hfloor hlog
      _ = 2 * v p := by dsimp [v]; ring
  have hlogfac : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast N.factorial_pos)
    exact_mod_cast N.factorial_le_pow
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply (mul_le_mul_iff_right₀ hpos).mp
  nlinarith [hsum, hfac, hlogfac]

def smoothPart (Y n : ℕ) : ℕ :=
  ∏ p ∈ primesBetween 0 Y, p ^ n.factorization p

noncomputable def smoothLog (Y n : ℕ) : ℝ :=
  ∑ p ∈ primesBetween 0 Y, (n.factorization p : ℝ) * Real.log (p : ℝ)

theorem log_smoothPart (Y n : ℕ) : Real.log (smoothPart Y n : ℝ) = smoothLog Y n := by
  unfold smoothPart smoothLog
  rw [Nat.cast_prod, Real.log_prod]
  · simp only [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hprime := (mem_filter.mp hp).2
    exact_mod_cast (pow_ne_zero (n.factorization p) hprime.ne_zero)

private theorem sum_factorization_Icc (X p : ℕ) :
    (∑ n ∈ Icc 1 X, n.factorization p) = X.factorial.factorization p := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ X + 1), ih, Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero X) X.factorial_ne_zero]
    simp [add_comm]

theorem sum_smoothLog_le (Y X : ℕ) (hY : 2 ≤ Y) :
    (∑ n ∈ Icc 1 X, smoothLog Y n) ≤ (X : ℝ) * (4 * Real.log (Y : ℝ)) := by
  classical
  unfold smoothLog
  rw [sum_comm]
  calc
    _ = ∑ p ∈ primesBetween 0 Y, (X.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
      apply sum_congr rfl
      intro p _
      rw [← sum_mul, ← Nat.cast_sum, sum_factorization_Icc]
    _ ≤ ∑ p ∈ primesBetween 0 Y, (X : ℝ) * (2 * (Real.log (p : ℝ) / p)) := by
      apply sum_le_sum
      intro p hp
      have hprime := (mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
      have hp1 : 0 < (p : ℝ) - 1 := by linarith
      have hpp : 0 < (p : ℝ) := by linarith
      have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hprime.one_le]
        norm_num
      have hx : (X.factorial.factorization p : ℝ) ≤ (X : ℝ) / ((p : ℝ) - 1) := by
        calc
          _ ≤ ((X / (p - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.factorization_factorial_le_div_pred hprime X
          _ ≤ (X : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
          _ = _ := by rw [hsub]
      have hscale : (X : ℝ) / ((p : ℝ) - 1) ≤ 2 * (X : ℝ) / p := by
        apply (div_le_div_iff₀ hp1 hpp).mpr
        nlinarith [mul_nonneg (Nat.cast_nonneg X : (0 : ℝ) ≤ X) (sub_nonneg.mpr hp2)]
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      calc
        _ ≤ (2 * (X : ℝ) / p) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right (hx.trans hscale) hlog
        _ = _ := by ring
    _ = (X : ℝ) * (2 * ∑ p ∈ primesBetween 0 Y, Real.log (p : ℝ) / p) := by
      simp only [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg X)
      linarith [prime_log_div_sum_le Y hY]

end A071324.PrimeShell

end

/- Source module: SmoothBadBound.lean -/
section

/-! A finite-sample bound for the exceptional large small-prime parts. -/

namespace A071324.PrimeShell

open Finset

theorem smoothLog_nonneg (Y n : ℕ) : 0 ≤ smoothLog Y n := by
  apply sum_nonneg
  intro p hp
  have hprime := (mem_filter.mp hp).2
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hprime.one_le))

theorem smoothPart_bad_fraction_le (Y C X : ℕ) (hY : 2 ≤ Y) (hC : 0 < C) (hX : 0 < X) :
    ((((Icc 1 X).filter (fun n => Y ^ C < smoothPart Y n)).card : ℝ) / X) ≤ 4 / C := by
  classical
  let bad := (Icc 1 X).filter (fun n => Y ^ C < smoothPart Y n)
  have hrY : 0 < Real.log (Y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hlower (n : ℕ) (hn : n ∈ bad) : (C : ℝ) * Real.log (Y : ℝ) ≤ smoothLog Y n := by
    have hpow : 0 < Y ^ C := pow_pos (by omega) _
    have hle : Y ^ C ≤ smoothPart Y n := (mem_filter.mp hn).2.le
    have hlog := Real.log_le_log (show 0 < ((Y ^ C : ℕ) : ℝ) by exact_mod_cast hpow)
      (show ((Y ^ C : ℕ) : ℝ) ≤ smoothPart Y n by exact_mod_cast hle)
    simpa only [Nat.cast_pow, Real.log_pow, log_smoothPart] using hlog
  have hsum : (bad.card : ℝ) * ((C : ℝ) * Real.log (Y : ℝ)) ≤
      (X : ℝ) * (4 * Real.log (Y : ℝ)) := by
    calc
      _ = ∑ _n ∈ bad, (C : ℝ) * Real.log (Y : ℝ) := by
        simp only [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ bad, smoothLog Y n := sum_le_sum hlower
      _ ≤ ∑ n ∈ Icc 1 X, smoothLog Y n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => smoothLog_nonneg Y n)
      _ ≤ _ := sum_smoothLog_le Y X hY
  apply (div_le_div_iff₀ (show 0 < (X : ℝ) by exact_mod_cast hX)
    (show 0 < (C : ℝ) by exact_mod_cast hC)).mpr
  change (bad.card : ℝ) * (C : ℝ) ≤ 4 * (X : ℝ)
  apply (mul_le_mul_iff_left₀ hrY).mp
  nlinarith only [hsum]

end A071324.PrimeShell

end

/- Source module: SmoothPartCells.lean -/
section

/-! Small-prime valuation cells and agreement of divisor tests at a cutoff. -/

namespace A071324.PrimeShell

open Finset

theorem smoothPart_pos (Y n : ℕ) : 0 < smoothPart Y n :=
  prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _

theorem factorization_smoothPart (Y n q : ℕ) :
    (smoothPart Y n).factorization q =
      if q ∈ primesBetween 0 Y then n.factorization q else 0 := by
  classical
  unfold smoothPart
  rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (mem_filter.mp hp).2.ne_zero)]
  calc
    _ = ∑ p ∈ primesBetween 0 Y, if p = q then n.factorization q else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2.factorization_pow]
      by_cases he : p = q
      · subst p
        simp
      · simp [he, Ne.symm he]
    _ = _ := by simp

theorem smoothPart_eq_iff_on_primes {Y n S : ℕ} (hS : smoothPart Y S = S) :
    smoothPart Y n = S ↔ ∀ p ∈ primesBetween 0 Y, n.factorization p = S.factorization p := by
  constructor
  · intro he p hp
    have h := congrArg (fun k : ℕ => k.factorization p) he
    simpa [factorization_smoothPart, hp] using h
  · intro hs
    calc
      smoothPart Y n = smoothPart Y S := by
        unfold smoothPart
        apply prod_congr rfl
        intro p hp
        rw [hs p hp]
      _ = S := hS

theorem smoothPart_idem (Y n : ℕ) : smoothPart Y (smoothPart Y n) = smoothPart Y n := by
  change (∏ p ∈ primesBetween 0 Y, p ^ (smoothPart Y n).factorization p) =
    ∏ p ∈ primesBetween 0 Y, p ^ n.factorization p
  apply prod_congr rfl
  intro p hp
  rw [factorization_smoothPart, if_pos hp]

/-- A congruence description valid for arbitrary natural inputs, including zero. -/
def inValuationCell (Y S n : ℕ) : Prop :=
  ∀ p ∈ primesBetween 0 Y, p ^ S.factorization p ∣ n ∧ ¬p ^ (S.factorization p+1) ∣ n

def valuationCellModulus (Y S : ℕ) : ℕ :=
  ∏ p ∈ primesBetween 0 Y, p ^ (S.factorization p + 1)

theorem smoothPart_eq_iff_cell {Y S n : ℕ} (hn : 0 < n) (hS : smoothPart Y S = S) :
    smoothPart Y n = S ↔ inValuationCell Y S n := by
  rw [smoothPart_eq_iff_on_primes hS]
  constructor
  · intro h p hp
    have hprime := (mem_filter.mp hp).2
    rw [hprime.pow_dvd_iff_le_factorization hn.ne', hprime.pow_dvd_iff_le_factorization hn.ne']
    have he := h p hp
    omega
  · intro h p hp
    have hprime := (mem_filter.mp hp).2
    have he := h p hp
    rw [hprime.pow_dvd_iff_le_factorization hn.ne', hprime.pow_dvd_iff_le_factorization hn.ne'] at he
    omega

theorem inValuationCell_periodic (Y S : ℕ) :
    Function.Periodic (inValuationCell Y S) (valuationCellModulus Y S) := by
  intro n
  apply propext
  have hd {d : ℕ} (h : d ∣ valuationCellModulus Y S) :
      (d ∣ n + valuationCellModulus Y S) ↔ d ∣ n := by
    exact (Nat.dvd_add_iff_left h).symm
  have powers (p : ℕ) (hp : p ∈ primesBetween 0 Y) :
      p ^ (S.factorization p + 1) ∣ valuationCellModulus Y S :=
    dvd_prod_of_mem _ hp
  constructor
  · intro h p hp
    have h1 := powers p hp
    have h0 := (pow_dvd_pow p (Nat.le_succ _)).trans h1
    exact ⟨(hd h0).mp (h p hp).1, fun hx => (h p hp).2 ((hd h1).mpr hx)⟩
  · intro h p hp
    have h1 := powers p hp
    have h0 := (pow_dvd_pow p (Nat.le_succ _)).trans h1
    exact ⟨(hd h0).mpr (h p hp).1, fun hx => (h p hp).2 ((hd h1).mp hx)⟩

theorem dvd_iff_of_small_factorization {Z d a b : ℕ} (hd : 0 < d) (hZ : d ≤ Z)
    (ha : 0 < a) (hb : 0 < b)
    (he : ∀ p ∈ primesBetween 0 Z, a.factorization p = b.factorization p) :
    d ∣ a ↔ d ∣ b := by
  rw [← Nat.factorization_prime_le_iff_dvd hd.ne' ha.ne',
    ← Nat.factorization_prime_le_iff_dvd hd.ne' hb.ne']
  have hi (p : ℕ) (hp : Nat.Prime p) :
      (d.factorization p ≤ a.factorization p) ↔ (d.factorization p ≤ b.factorization p) := by
    by_cases h : p ≤ Z
    · rw [he p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, h⟩, hp⟩)]
    · rw [Nat.factorization_eq_zero_of_lt (by omega : d < p)]
      simp
  exact ⟨fun h p hp => (hi p hp).mp (h p hp), fun h p hp => (hi p hp).mpr (h p hp)⟩

theorem dvd_smoothPart_iff {Y d n : ℕ} (hd : 0 < d) (hy : d ≤ Y) (hn : 0 < n) :
    d ∣ n ↔ d ∣ smoothPart Y n := by
  apply dvd_iff_of_small_factorization hd hy hn (smoothPart_pos Y n)
  intro p hp
  rw [factorization_smoothPart, if_pos hp]

theorem dvd_iff_empty_shell {Y Z d n : ℕ} (hd : 0 < d) (hz : d ≤ Z) (hn : 0 < n)
    (h0 : ∀ p ∈ primesBetween Y Z, ¬p ∣ n) :
    d ∣ n ↔ d ∣ smoothPart Y n := by
  apply dvd_iff_of_small_factorization hd hz hn (smoothPart_pos Y n)
  intro p hp
  rw [factorization_smoothPart]
  split_ifs with hsmall
  · rfl
  · obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
    have hY : Y < p := by
      by_contra! h
      exact hsmall (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos, h⟩, hprime⟩)
    exact Nat.factorization_eq_zero_of_not_dvd
      (h0 p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hY, (mem_Ioc.mp hmem).2⟩, hprime⟩))

theorem dvd_iff_single_shell {Y Z d n q : ℕ} (hd : 0 < d) (hz : d ≤ Z) (hn : 0 < n)
    (hq : Nat.Prime q) (hYq : Y < q)
    (h1 : ∀ p ∈ primesBetween Y Z, n.factorization p = if p = q then 1 else 0) :
    d ∣ n ↔ d ∣ smoothPart Y n * q := by
  apply dvd_iff_of_small_factorization hd hz hn (Nat.mul_pos (smoothPart_pos Y n) hq.pos)
  intro p hp
  rw [Nat.factorization_mul (smoothPart_pos Y n).ne' hq.ne_zero, Finsupp.add_apply,
    factorization_smoothPart, hq.factorization]
  obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
  by_cases hsmall : p ≤ Y
  · have hgood : p ∈ primesBetween 0 Y := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos, hsmall⟩, hprime⟩
    have hne : p ≠ q := by omega
    simp [hgood, hne]
  · have hno : p ∉ primesBetween 0 Y := by
      intro h
      exact hsmall (mem_Ioc.mp (mem_filter.mp h).1).2
    have hshell : p ∈ primesBetween Y Z :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, (mem_Ioc.mp hmem).2⟩, hprime⟩
    rw [h1 p hshell]
    by_cases he : p = q
    · subst p
      simp [hno]
    · simp [hno, he]

/-- The larger-prime factors are unrestricted in both shell predicates. -/
def shellZero (Y Z n : ℕ) : Prop :=
  ∀ p ∈ primesBetween Y Z, ¬p ∣ n

def shellOne (Y U V Z n : ℕ) : Prop :=
  ∃ p ∈ primesBetween U V, p ∣ n ∧ ¬p^2 ∣ n ∧
    ∀ q ∈ primesBetween Y Z, q ≠ p → ¬q ∣ n

theorem singletonShell_dvd_witness {Y U V Z n : ℕ} (hn : 0 < n) (hYU : Y ≤ U)
    (hc : shellOne Y U V Z n) :
    ∃ p ∈ primesBetween U V, ∀ d : ℕ, 0 < d → d ≤ Z →
      (d ∣ n ↔ d ∣ smoothPart Y n * p) := by
  obtain ⟨p, hp, hpn, hsquare, hother⟩ := hc
  obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
  have hYp : Y < p := lt_of_le_of_lt hYU (mem_Ioc.mp hmem).1
  have hone : n.factorization p = 1 := by
    have hlo := (hprime.dvd_iff_one_le_factorization hn.ne').mp hpn
    rw [hprime.pow_dvd_iff_le_factorization hn.ne'] at hsquare
    omega
  refine ⟨p, hp, ?_⟩
  intro d hd hz
  apply dvd_iff_single_shell hd hz hn hprime hYp
  intro q hq
  by_cases he : q = p
  · subst q
    simp [hone]
  · simpa only [if_neg he] using Nat.factorization_eq_zero_of_not_dvd (hother q hq he)

end A071324.PrimeShell

end

/- Source module: GoodCells.lean -/
section

/-! Partition a cutoff band into attained smooth-part classes and one exceptional set. -/

namespace A071324.PrimeShell

open Finset Filter A071324.Density
open scoped Topology

noncomputable def goodIndices (Y C : ℕ) (test : ℝ → Prop) : Finset ℕ := by
  classical
  exact (Icc 1 (Y^C)).filter (fun S => smoothPart Y S = S ∧ test (cutoff Y S))

theorem mem_goodIndices {Y C S : ℕ} {test : ℝ → Prop} :
    S ∈ goodIndices Y C test ↔ 1 ≤ S ∧ S ≤ Y^C ∧ smoothPart Y S = S ∧ test (cutoff Y S) := by
  classical
  simp only [goodIndices, mem_filter, mem_Icc, and_assoc]

theorem goodCells_disjoint (Y C : ℕ) (test : ℝ → Prop) :
    DisjointOnPos (goodIndices Y C test) (inValuationCell Y) := by
  intro S hS T hT hne n hn hSn hTn
  have heS := (smoothPart_eq_iff_cell hn (mem_goodIndices.mp hS).2.2.1).mpr hSn
  have heT := (smoothPart_eq_iff_cell hn (mem_goodIndices.mp hT).2.2.1).mpr hTn
  exact hne (heS.symm.trans heT)

theorem goodCells_cover_iff {Y C n : ℕ} {test : ℝ → Prop} (hn : 0 < n) :
    finiteUnion (goodIndices Y C test) (inValuationCell Y) n ↔
      test (cutoff Y n) ∧ smoothPart Y n ≤ Y^C := by
  have hcut : cutoff Y n = cutoff Y (smoothPart Y n) :=
    cutoff_congr fun _ hd hy => dvd_smoothPart_iff hd hy hn
  constructor
  · rintro ⟨S, hS, hcell⟩
    obtain ⟨_, hsmall, hfixed, ht⟩ := mem_goodIndices.mp hS
    have he := (smoothPart_eq_iff_cell hn hfixed).mpr hcell
    rw [hcut, he]
    exact ⟨ht, hsmall⟩
  · rintro ⟨ht, hsmall⟩
    have hfixed := smoothPart_idem Y n
    refine ⟨smoothPart Y n, mem_goodIndices.mpr ⟨smoothPart_pos Y n, hsmall, hfixed, ?_⟩,
      (smoothPart_eq_iff_cell hn hfixed).mp rfl⟩
    rwa [← hcut]

theorem goodCell_subset_band {Y C S n : ℕ} {test : ℝ → Prop} (hS : S ∈ goodIndices Y C test)
    (hn : 0 < n) (hc : inValuationCell Y S n) : test (cutoff Y n) :=
  ((goodCells_cover_iff hn).mp ⟨S, hS, hc⟩).1

theorem valuationCellModulus_pos (Y S : ℕ) : 0 < valuationCellModulus Y S :=
  prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _

theorem tendsto_freq_valuationCell (Y S : ℕ) :
    Tendsto (freq (inValuationCell Y S)) atTop
      (𝓝 (periodMean (inValuationCell Y S) (valuationCellModulus Y S))) :=
  tendsto_freq_periodic (valuationCellModulus_pos Y S) (inValuationCell_periodic Y S)

theorem sum_good_periodMeans_ge (Y C : ℕ) (test : ℝ → Prop) (hY : 2 ≤ Y) (hC : 0 < C) :
    periodMean (fun n => test (cutoff Y n)) Y.factorial - 4/(C : ℝ) ≤
      ∑ S ∈ goodIndices Y C test, periodMean (inValuationCell Y S) (valuationCellModulus Y S) := by
  let Bad (n : ℕ) : Prop := Y^C < smoothPart Y n
  apply sum_cell_density_ge_of_bad_bound (goodIndices Y C test) (inValuationCell Y)
    (fun S => periodMean (inValuationCell Y S) (valuationCellModulus Y S))
    (fun n => test (cutoff Y n)) Bad _ _ (goodCells_disjoint Y C test)
    (fun S _ => tendsto_freq_valuationCell Y S)
  · apply tendsto_freq_periodic (Nat.factorial_pos Y)
    intro n
    exact congrArg test (cutoff_periodic Y n)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    simpa only [freq, tally, Bad] using smoothPart_bad_fraction_le Y C N hY hC hN
  · intro n hn htest
    by_cases hs : smoothPart Y n ≤ Y^C
    · exact Or.inl ((goodCells_cover_iff hn).mpr ⟨htest, hs⟩)
    · exact Or.inr (lt_of_not_ge hs)

end A071324.PrimeShell

end

/- Source module: Separation.lean -/
section

namespace A071324.PrimeShell

noncomputable abbrev normalizedValue (n : ℕ) : ℝ := (chi n : ℝ) / (n : ℝ)

def AgreesThrough (Z n m : ℕ) : Prop := ∀ d, 0 < d → d ≤ Z → (d ∣ n ↔ d ∣ m)

noncomputable def shellUnit (V : ℕ) : ℝ := 1 / (16 * (V : ℝ))

theorem shellUnit_pos {V : ℕ} (hV : 0 < V) : 0 < shellUnit V := by
  unfold shellUnit
  positivity

private theorem triangle (x y z : ℝ) : |x-z| ≤ |x-y| + |y-z| := by
  calc
    |x-z| = |(x-y) + (y-z)| := by ring_nf
    _ ≤ |x-y| + |y-z| := abs_add_le _ _

theorem normalized_close_of_dvd_agree {Z n s : ℕ} (hZ : 0 < Z)
    (hn : 0 < n) (hs : 0 < s) (h : AgreesThrough Z n s) :
    |normalizedValue n - normalizedValue s| ≤ 2 / (Z : ℝ) := by
  have a := cutoff_error hZ hn
  have b := cutoff_error hZ hs
  rw [cutoff_congr h] at a
  have tr := triangle (normalizedValue n) (cutoff Z s) (normalizedValue s)
  rw [abs_sub_comm (cutoff Z s) (normalizedValue s)] at tr
  change |normalizedValue n - cutoff Z s| ≤ _ at a
  change |normalizedValue s - cutoff Z s| ≤ _ at b
  calc
    _ ≤ 1 / (Z : ℝ) + 1 / (Z : ℝ) := tr.trans (add_le_add a b)
    _ = 2 / (Z : ℝ) := by ring

private theorem normalized_close_shell {V n s : ℕ} (hV : 0 < V)
    (hn : 0 < n) (hs : 0 < s) (h : AgreesThrough (32*V) n s) :
    |normalizedValue n - normalizedValue s| ≤ shellUnit V := by
  calc
    _ ≤ 2 / ((32*V : ℕ) : ℝ) :=
      normalized_close_of_dvd_agree (Nat.mul_pos (by decide) hV) hn hs h
    _ = shellUnit V := by
      have hv : (V : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
      simp only [shellUnit, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hv]
      ring

theorem shell_prime_gap {V s p : ℕ} (hV : 0 < V) (hs : 0 < s)
    (hp : p.Prime) (hsp : s < p) (hpV : p ≤ V) :
    8 * shellUnit V ≤ |normalizedValue (s*p) - normalizedValue s| := by
  change 8 * shellUnit V ≤ |(chi (s*p) : ℝ) / ((s*p : ℕ) : ℝ) -
    (chi s : ℝ) / (s : ℝ)|
  rw [prime_mul_separation hs hp hsp]
  have hv : (V : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpV' : (p : ℝ) ≤ (V : ℝ) := by exact_mod_cast hpV
  calc
    8 * shellUnit V = (1/2 : ℝ) / (V : ℝ) := by
      unfold shellUnit
      field_simp [hv]
      ring
    _ ≤ (1/2 : ℝ) / (p : ℝ) := div_le_div_of_nonneg_left (by norm_num) hp' hpV'
    _ ≤ _ := div_le_div_of_nonneg_right (normalized_bounds hs).1 hp'.le

/-- One decision for the entire cell. In the second alternative the same lower
bound applies simultaneously to every eligible prime and every agreeing integer. -/
theorem select_shell_arm {V s : ℕ} (hV : 0 < V) (hs : 0 < s) (t : ℝ) :
    (∀ n, 0 < n → AgreesThrough (32*V) n s →
      3 * shellUnit V ≤ |normalizedValue n-t|) ∨
    (∀ p, p.Prime → s < p → p ≤ V → ∀ n, 0 < n → AgreesThrough (32*V) n (s*p) →
      3 * shellUnit V ≤ |normalizedValue n-t|) := by
  by_cases far : 4 * shellUnit V ≤ |normalizedValue s-t|
  · left
    intro n hn h
    have near := normalized_close_shell hV hn hs h
    have tr := triangle (normalizedValue s) (normalizedValue n) t
    rw [abs_sub_comm (normalizedValue s) (normalizedValue n)] at tr
    linarith
  · right
    intro p hp hsp hpV n hn h
    have near := normalized_close_shell hV hn (Nat.mul_pos hs hp.pos) h
    have gap := shell_prime_gap hV hs hp hsp hpV
    have t1 := triangle (normalizedValue (s*p)) t (normalizedValue s)
    have t2 := triangle (normalizedValue (s*p)) (normalizedValue n) t
    rw [abs_sub_comm t (normalizedValue s)] at t1
    rw [abs_sub_comm (normalizedValue (s*p)) (normalizedValue n)] at t2
    push_neg at far
    linarith

end A071324.PrimeShell

end

/- Source module: ActualShellSeparation.lean -/
section

namespace A071324.PrimeShell

theorem cutoff_smoothPart {Y n : ℕ} (hn : 0 < n) :
    cutoff Y n = cutoff Y (smoothPart Y n) := by
  exact cutoff_congr (fun _ hd hy => dvd_smoothPart_iff hd hy hn)

theorem cutoff_on_smooth_cell {Y n s : ℕ} (hn : 0 < n) (hs : smoothPart Y n = s) :
    cutoff Y n = cutoff Y s := (cutoff_smoothPart hn).trans (congrArg (cutoff Y) hs)

/-- The choice is made once per small-prime cell. -/
def selectedShell (empty : Bool) (Y U V n : ℕ) : Prop :=
  if empty then shellZero Y (32*V) n else shellOne Y U V (32*V) n

theorem actual_shell_separation {Y U V s : ℕ} (hV : 0 < V) (hs : 0 < s)
    (hYU : Y ≤ U) (hsU : s ≤ U) (t : ℝ) :
    ∃ empty : Bool, ∀ n, 0 < n → smoothPart Y n = s →
      selectedShell empty Y U V n →
      cutoff Y n = cutoff Y s ∧ 3 * shellUnit V ≤ |normalizedValue n - t| := by
  rcases select_shell_arm hV hs t with he | hp
  · refine ⟨true, ?_⟩
    intro n hn hcell hzero
    have hz : shellZero Y (32*V) n := by simpa [selectedShell] using hzero
    refine ⟨cutoff_on_smooth_cell hn hcell, he n hn ?_⟩
    intro d hd hZ
    simpa only [hcell] using (dvd_iff_empty_shell hd hZ hn hz)
  · refine ⟨false, ?_⟩
    intro n hn hcell hone
    have ho : shellOne Y U V (32*V) n := by simpa [selectedShell] using hone
    obtain ⟨p,hpMem,hagree⟩ := singletonShell_dvd_witness hn hYU ho
    have prime := (Finset.mem_filter.mp hpMem).2
    obtain ⟨hUp,hpV⟩ := Finset.mem_Ioc.mp ((Finset.mem_filter.mp hpMem).1)
    refine ⟨cutoff_on_smooth_cell hn hcell, hp p prime (lt_of_le_of_lt hsU hUp) hpV n hn ?_⟩
    intro d hd hZ
    simpa only [hcell] using hagree d hd hZ

end A071324.PrimeShell

end

/- Source module: ShellBounds.lean -/
section

/-! Uniform positive multiplicative weight for the two finite prime alternatives. -/

namespace A071324.PrimeShell

open Finset

noncomputable def emptyShellWeight (U V : ℕ) : ℝ :=
  ∏ p ∈ primesBetween U V, (1 - (1 : ℝ) / p)

theorem reciprocalMass_split {U V W : ℕ} (huv : U ≤ V) (hvw : V ≤ W) :
    reciprocalMass U W = reciprocalMass U V + reciprocalMass V W := by
  have he : primesBetween U W = primesBetween U V ∪ primesBetween V W := by
    ext p
    simp only [primesBetween, mem_union, mem_filter, mem_Ioc]
    by_cases hp : p ≤ V <;> grind
  have hd : Disjoint (primesBetween U V) (primesBetween V W) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp h1).1).2)
      (mem_Ioc.mp (mem_filter.mp h2).1).1
  simp only [reciprocalMass, he, sum_union hd]

private theorem le_pow_succ_self {Y : ℕ} (hY : 2 ≤ Y) (C : ℕ) : Y ≤ Y ^ (C+1) := by
  have hpow : 0 < Y ^ C := pow_pos (by omega) C
  simpa only [pow_succ, one_mul] using
    (Nat.mul_le_mul_right Y (show 1 ≤ Y ^ C by omega))

theorem reciprocalMass_power_le (Y C : ℕ) (hY : 2 ≤ Y) :
    reciprocalMass Y (Y ^ (C + 1)) ≤ 2 * ((C + 1 : ℕ) : ℝ) := by
  let U := Y ^ (C+1)
  have hYU : Y ≤ U := le_pow_succ_self hY C
  have hlog : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hsub : primesBetween Y U ⊆ primesBetween 0 U := by
    intro p hp
    obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos, (mem_Ioc.mp hmem).2⟩, hprime⟩
  have h1 : Real.log (Y : ℝ) * reciprocalMass Y U ≤
      ∑ p ∈ primesBetween 0 U, Real.log (p : ℝ) / p := by
    unfold reciprocalMass
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ primesBetween Y U, Real.log (p : ℝ) / p := by
        apply sum_le_sum
        intro p hp
        have hlt := (mem_Ioc.mp (mem_filter.mp hp).1).1
        have hle := Real.log_le_log (show 0 < (Y : ℝ) by exact_mod_cast (show 0 < Y by omega))
          (show (Y : ℝ) ≤ p by exact_mod_cast hlt.le)
        simpa only [mul_one_div] using div_le_div_of_nonneg_right hle (Nat.cast_nonneg p)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (by
        intro p hp _
        have hprime := (mem_filter.mp hp).2
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le)) (Nat.cast_nonneg p))
  have h2 := prime_log_div_sum_le U (hY.trans hYU)
  have hlogU : Real.log (U : ℝ) = ((C + 1 : ℕ) : ℝ) * Real.log (Y : ℝ) := by
    simp only [U, Nat.cast_pow, Real.log_pow]
  rw [hlogU] at h2
  apply (mul_le_mul_iff_right₀ hlog).mp
  change Real.log (Y : ℝ) * reciprocalMass Y U ≤ _
  calc
    _ ≤ _ := h1.trans h2
    _ = _ := by ring

theorem reciprocalMass_tail_le (V : ℕ) (hV : 0 < V) :
    reciprocalMass V (32 * V) ≤ 32 := by
  have hr : 0 < (V : ℝ) := by exact_mod_cast hV
  have hsub : primesBetween V (32 * V) ⊆ Ioc 0 (32 * V) := by
    intro p hp
    obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨hprime.pos, (mem_Ioc.mp hmem).2⟩
  calc
    reciprocalMass V (32 * V) ≤ ∑ _p ∈ primesBetween V (32 * V), (1 : ℝ) / V := by
      apply sum_le_sum
      intro p hp
      apply one_div_le_one_div_of_le hr
      exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le
    _ ≤ ∑ _p ∈ Ioc 0 (32 * V), (1 : ℝ) / V :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = 32 := by
      simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat]
      field_simp

private theorem neg_twice_le_log_one_sub (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    -2*u ≤ Real.log (1-u) := by
  have hv : 0 < 1-u := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [Real.log_inv] at h
  have hfrac : (1-u)⁻¹ - 1 ≤ 2*u := by
    calc
      _ = u / (1-u) := by field_simp; ring
      _ ≤ _ := (div_le_iff₀ hv).mpr (by nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')])
  linarith

theorem exp_neg_twice_mass_le_weight (U V : ℕ) :
    Real.exp (-2 * reciprocalMass U V) ≤ emptyShellWeight U V := by
  have hu (p : ℕ) (hp : p ∈ primesBetween U V) : (1 : ℝ) / p ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (mem_filter.mp hp).2.two_le)
  have hf (p : ℕ) (hp : p ∈ primesBetween U V) : 0 < 1 - (1 : ℝ) / p := by
    linarith [hu p hp]
  have hpos : 0 < emptyShellWeight U V := Finset.prod_pos hf
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  unfold emptyShellWeight reciprocalMass
  rw [Real.log_prod (fun p hp => (hf p hp).ne'), mul_sum]
  apply sum_le_sum
  intro p hp
  exact neg_twice_le_log_one_sub _ (by positivity) (hu p hp)

theorem exists_shell_with_weight (Y C : ℕ) (hY : 2 ≤ Y) :
    ∃ V : ℕ, Y ^ (C+1) < V ∧ (1 : ℝ)/2 ≤ reciprocalMass (Y^(C+1)) V ∧
      reciprocalMass (Y^(C+1)) V ≤ 1 ∧
      Real.exp (-2 * (2 * ((C+1 : ℕ) : ℝ) + 33)) ≤ emptyShellWeight Y (32*V) := by
  let U := Y ^ (C+1)
  have hYU : Y ≤ U := le_pow_succ_self hY C
  obtain ⟨V, hUV, hhalf, hcap⟩ := exists_reciprocalMass_cutoff U (by omega)
  refine ⟨V, hUV, hhalf, hcap, ?_⟩
  have htail := reciprocalMass_tail_le V (by omega)
  have hpow : reciprocalMass Y U ≤ 2 * ((C+1 : ℕ) : ℝ) :=
    reciprocalMass_power_le Y C hY
  have hmass : reciprocalMass Y (32*V) ≤ 2 * ((C+1 : ℕ) : ℝ) + 33 := by
    rw [reciprocalMass_split hYU (by omega : U ≤ 32*V),
      reciprocalMass_split hUV.le (by omega : V ≤ 32*V)]
    linarith
  exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_twice_mass_le_weight Y (32*V))

end A071324.PrimeShell

end

/- Source module: CellCoprimality.lean -/
section

/-! Coprimality and totient for the squarefree large-prime modulus. -/

namespace A071324.PrimeShell

open Finset

def shellModulus (Y Z : ℕ) : ℕ := ∏ p ∈ primesBetween Y Z, p

theorem shellModulus_pos (Y Z : ℕ) : 0 < shellModulus Y Z :=
  prod_pos fun p hp => (mem_filter.mp hp).2.pos

theorem dvd_shellModulus {p Y Z : ℕ} (hp : p ∈ primesBetween Y Z) : p ∣ shellModulus Y Z :=
  dvd_prod_of_mem id hp

theorem valuationCellModulus_coprime_prime {Y S p : ℕ} (hp : p.Prime) (hYp : Y < p) :
    (valuationCellModulus Y S).Coprime p := by
  apply Nat.coprime_prod_left_iff.mpr
  intro q hq
  obtain ⟨hmem, hprime⟩ := mem_filter.mp hq
  have hqY := (mem_Ioc.mp hmem).2
  exact ((Nat.coprime_primes hprime hp).mpr (by omega)).pow_left _

theorem valuationCellModulus_coprime_shellModulus (Y S Z : ℕ) :
    (valuationCellModulus Y S).Coprime (shellModulus Y Z) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
  exact valuationCellModulus_coprime_prime hprime (mem_Ioc.mp hmem).1

theorem valuationCellModulus_coprime_prime_mul_shellModulus {Y S Z p : ℕ} (hp : p.Prime)
    (hYp : Y < p) : (valuationCellModulus Y S).Coprime (p * shellModulus Y Z) := by
  exact Nat.coprime_mul_iff_right.mpr ⟨valuationCellModulus_coprime_prime hp hYp,
    valuationCellModulus_coprime_shellModulus Y S Z⟩

theorem shellZero_iff_coprime (Y Z n : ℕ) :
    shellZero Y Z n ↔ n.Coprime (shellModulus Y Z) := by
  unfold shellZero shellModulus
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp
    exact (((mem_filter.mp hp).2.coprime_iff_not_dvd).mpr (h p hp)).symm
  · intro h p hp
    exact ((mem_filter.mp hp).2.coprime_iff_not_dvd).mp (h p hp).symm

def fixedShell (Y Z p n : ℕ) : Prop :=
  p ∣ n ∧ ¬p^2 ∣ n ∧ ∀ q ∈ primesBetween Y Z, q ≠ p → ¬q ∣ n

theorem fixedShell_mul_iff {Y Z p : ℕ} (hp : p ∈ primesBetween Y Z) (m : ℕ) :
    fixedShell Y Z p (p*m) ↔ (shellModulus Y Z).Coprime m := by
  have hpprime := (mem_filter.mp hp).2
  have hsqr : p^2 ∣ p*m ↔ p ∣ m := by
    rw [pow_two]
    exact Nat.mul_dvd_mul_iff_left hpprime.pos
  constructor
  · rintro ⟨_, hsq, hother⟩
    apply Nat.Coprime.symm
    apply (shellZero_iff_coprime Y Z m).mp
    intro q hq hqm
    by_cases hqp : q = p
    · subst q
      exact hsq (hsqr.mpr hqm)
    · exact hother q hq hqp (dvd_mul_of_dvd_right hqm p)
  · intro h
    have hzero := (shellZero_iff_coprime Y Z m).mpr h.symm
    refine ⟨dvd_mul_right p m, fun hsq => hzero p hp (hsqr.mp hsq), ?_⟩
    intro q hq hqp hdiv
    have hprime := (mem_filter.mp hq).2
    have hnot : ¬q ∣ p := hprime.coprime_iff_not_dvd.mp
      ((Nat.coprime_primes hprime hpprime).mpr hqp)
    exact (hprime.dvd_mul.mp hdiv).elim hnot (hzero q hq)

private theorem totient_prime_prod (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p-1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self _ _)
    have hprimes (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ s, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hprime (hprimes q hq)).mpr (fun he => hp (he ▸ hq))
    rw [prod_insert hp, prod_insert hp, Nat.totient_mul hc, Nat.totient_prime hprime, ih hprimes]

theorem totient_shellModulus (Y Z : ℕ) :
    (shellModulus Y Z).totient = ∏ p ∈ primesBetween Y Z, (p-1) :=
  totient_prime_prod _ (fun _ hp => (mem_filter.mp hp).2)

theorem totient_shellModulus_div_eq_weight (Y Z : ℕ) :
    (((shellModulus Y Z).totient : ℕ) : ℝ) / (shellModulus Y Z : ℝ) = emptyShellWeight Y Z := by
  rw [totient_shellModulus]
  unfold shellModulus emptyShellWeight
  rw [Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have hprime := (mem_filter.mp hp).2
  rw [Nat.cast_sub hprime.one_le, Nat.cast_one]
  have hr : (p : ℝ) ≠ 0 := by exact_mod_cast hprime.ne_zero
  field_simp

end A071324.PrimeShell

end

/- Source module: CRTCells.lean -/
section

/-! Exact finite Chinese-remainder counts for divisibility cells. -/

namespace A071324.CRT

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A pair of coprime residue conditions is equivalent to the product of the cells. -/
def cellsEquiv {m n : ℕ} (h : m.Coprime n)
    (P : ZMod m → Prop) (Q : ZMod n → Prop) :
    {x : ZMod (m * n) // P ((ZMod.chineseRemainder h x).1) ∧
      Q ((ZMod.chineseRemainder h x).2)} ≃
    {x : ZMod m // P x} × {y : ZMod n // Q y} := by
  let e := ZMod.chineseRemainder h
  refine
    { toFun := fun x => (⟨(e x.val).1, x.property.1⟩,
        ⟨(e x.val).2, x.property.2⟩)
      invFun := fun x => ⟨e.symm (x.1.val, x.2.val), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change P (e (e.symm (x.1.val, x.2.val))).1 ∧
      Q (e (e.symm (x.1.val, x.2.val))).2
    simpa using And.intro x.1.property x.2.property
  · intro x
    apply Subtype.ext
    exact e.symm_apply_apply x.val
  · intro x
    apply Prod.ext <;> apply Subtype.ext <;> simp

theorem card_cells {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (P : ZMod m → Prop) (Q : ZMod n → Prop) :
    Fintype.card {x : ZMod (m * n) // P ((ZMod.chineseRemainder h x).1) ∧
      Q ((ZMod.chineseRemainder h x).2)} =
    Fintype.card {x : ZMod m // P x} * Fintype.card {y : ZMod n // Q y} := by
  classical
  exact (Fintype.card_congr (cellsEquiv h P Q)).trans (Fintype.card_prod _ _)

/-- The exact fraction of residues satisfying a cell predicate. -/
def cellDensity (m : ℕ) [NeZero m] (P : ZMod m → Prop) : ℝ := by
  classical
  exact (Fintype.card {x : ZMod m // P x} : ℝ) / (m : ℝ)

theorem cellDensity_mul {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (P : ZMod m → Prop) (Q : ZMod n → Prop) :
    cellDensity (m * n) (fun x => P ((ZMod.chineseRemainder h x).1) ∧
      Q ((ZMod.chineseRemainder h x).2)) = cellDensity m P * cellDensity n Q := by
  classical
  -- Nat.card is independent of the Fintype chosen for the subtype predicate.
  have hcount :
      Nat.card {x : ZMod (m * n) // P ((ZMod.chineseRemainder h x).1) ∧
        Q ((ZMod.chineseRemainder h x).2)} =
      Nat.card {x : ZMod m // P x} * Nat.card {y : ZMod n // Q y} := by
    simpa only [Nat.card_prod] using Nat.card_congr (cellsEquiv h P Q)
  unfold cellDensity
  simp only [← Nat.card_eq_fintype_card, hcount, Nat.cast_mul]
  exact (div_mul_div_comm _ _ _ _).symm

theorem cells_natCast {m n : ℕ} (h : m.Coprime n) (k : ℕ) :
    ZMod.chineseRemainder h (k : ZMod (m * n)) =
      ((k : ZMod m), (k : ZMod n)) := by
  calc
    ZMod.chineseRemainder h (k : ZMod (m * n)) = (k : ZMod m × ZMod n) :=
      map_natCast (ZMod.chineseRemainder h) k
    _ = ((k : ZMod m), (k : ZMod n)) := by first | rfl | ext <;> simp

end

end A071324.CRT

end

/- Source module: CRTDensity.lean -/
section

/-! Exact independent densities for predicates of coprime periods. -/

open Filter
open scoped Topology

namespace A071324.CRT

noncomputable section

attribute [local instance] Classical.propDecidable

theorem periodCount_cast (q : ℕ) [NeZero q] (R : ZMod q → Prop) :
    A071324.Density.periodCount (fun k : ℕ => R (k : ZMod q)) q =
      Fintype.card {x : ZMod q // R x} := by
  classical
  unfold A071324.Density.periodCount
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun k _ => (k : ZMod q)) ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
  · intro k hk l hl he
    have hkq := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hlq := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
    have hv := congrArg ZMod.val he
    simpa only [ZMod.val_natCast_of_lt hkq, ZMod.val_natCast_of_lt hlq] using hv
  · intro x hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt,
      by simpa only [ZMod.natCast_zmod_val] using (Finset.mem_filter.mp hx).2⟩

theorem periodMean_cast (q : ℕ) [NeZero q] (R : ZMod q → Prop) :
    A071324.Density.periodMean (fun k : ℕ => R (k : ZMod q)) q =
      cellDensity q R := by
  simp only [A071324.Density.periodMean, periodCount_cast, cellDensity]

theorem periodic_cast (q : ℕ) (R : ZMod q → Prop) :
    Function.Periodic (fun k : ℕ => R (k : ZMod q)) q := by
  intro k
  simp

theorem tendsto_freq_cast (q : ℕ) (hq : 0 < q) (R : ZMod q → Prop) :
    letI : NeZero q := ⟨hq.ne'⟩
    Tendsto (A071324.Density.freq (fun k : ℕ => R (k : ZMod q))) atTop
      (𝓝 (cellDensity q R)) := by
  letI : NeZero q := ⟨hq.ne'⟩
  simpa only [periodMean_cast] using
    A071324.Density.tendsto_freq_periodic hq (periodic_cast q R)

theorem lift_periodic {P : ℕ → Prop} {q : ℕ} (hp : Function.Periodic P q) :
    (fun k : ℕ => P (k : ZMod q).val) = P := by
  funext k
  rw [ZMod.val_natCast, hp.map_mod_nat]

theorem cellDensity_lift {P : ℕ → Prop} {q : ℕ} [NeZero q]
    (hp : Function.Periodic P q) :
    cellDensity q (fun x : ZMod q => P x.val) =
      A071324.Density.periodMean P q := by
  rw [← periodMean_cast, lift_periodic hp]

theorem tendsto_freq_inter {P Q : ℕ → Prop} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : Function.Periodic P m)
    (hq : Function.Periodic Q n) (hc : m.Coprime n) :
    Tendsto (A071324.Density.freq (fun k => P k ∧ Q k)) atTop
      (𝓝 (A071324.Density.periodMean P m * A071324.Density.periodMean Q n)) := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  let R : ZMod (m * n) → Prop := fun x =>
    P (ZMod.chineseRemainder hc x).1.val ∧ Q (ZMod.chineseRemainder hc x).2.val
  have he : (fun k : ℕ => R (k : ZMod (m*n))) = fun k => P k ∧ Q k := by
    funext k
    dsimp only [R]
    rw [cells_natCast]
    simp only [ZMod.val_natCast, hp.map_mod_nat, hq.map_mod_nat]
  have hd : cellDensity (m*n) R =
      A071324.Density.periodMean P m * A071324.Density.periodMean Q n := by
    exact (cellDensity_mul hc (fun y : ZMod m => P y.val)
      (fun y : ZMod n => Q y.val)).trans
      (congrArg₂ (fun x y : ℝ => x * y) (cellDensity_lift hp) (cellDensity_lift hq))
  have h := tendsto_freq_cast (m*n) (Nat.mul_pos hm hn) R
  simpa only [he, hd] using h

end

end A071324.CRT

end

/- Source module: ShellCounts.lean -/
section

namespace A071324.PrimeShell

open Finset Filter A071324.Density
open scoped Topology BigOperators

theorem shellZero_periodic (Y Z : ℕ) :
    Function.Periodic (shellZero Y Z) (shellModulus Y Z) := by
  intro n
  apply propext
  unfold shellZero
  exact forall_congr' fun p => forall_congr' fun hp =>
    not_congr (Nat.dvd_add_iff_left (dvd_shellModulus hp)).symm

theorem fixedShell_periodic {Y Z p : ℕ} (hp : p ∈ primesBetween Y Z) :
    Function.Periodic (fixedShell Y Z p) (p * shellModulus Y Z) := by
  intro n
  apply propext
  have hsq : p^2 ∣ p * shellModulus Y Z := by
    rw [pow_two]
    exact Nat.mul_dvd_mul_left p (dvd_shellModulus hp)
  have hpdiv : p ∣ p * shellModulus Y Z := dvd_mul_right p _
  have hqdiv {q : ℕ} (hq : q ∈ primesBetween Y Z) :
      q ∣ p * shellModulus Y Z := dvd_mul_of_dvd_right (dvd_shellModulus hq) p
  unfold fixedShell
  rw [← Nat.dvd_add_iff_left hpdiv, ← Nat.dvd_add_iff_left hsq]
  have hr : (∀ q ∈ primesBetween Y Z, q ≠ p → ¬q ∣ n + p * shellModulus Y Z) ↔
      (∀ q ∈ primesBetween Y Z, q ≠ p → ¬q ∣ n) := by
    exact forall_congr' fun q => forall_congr' fun hq =>
      forall_congr' fun _ => not_congr (Nat.dvd_add_iff_left (hqdiv hq)).symm
  rw [hr]

theorem shellZero_periodMean (Y Z : ℕ) :
    periodMean (shellZero Y Z) (shellModulus Y Z) = emptyShellWeight Y Z := by
  classical
  have he : shellZero Y Z = (shellModulus Y Z).Coprime := by
    funext n
    exact propext ((shellZero_iff_coprime Y Z n).trans Nat.coprime_comm)
  have hc (L : ℕ) : periodCount L.Coprime L = L.totient := by
    unfold periodCount
    rw [Nat.totient_eq_card_coprime] <;> apply congrArg Finset.card <;>
      ext k <;> simp only [mem_filter]
  rw [he, periodMean, hc]
  exact totient_shellModulus_div_eq_weight Y Z

/-- Multiplication by p bijects coprime residues below L with the required
valuation-one classes below pL. The common numerator is the totient of L. -/
theorem fixedShell_periodCount {Y Z p : ℕ} (hp : p ∈ primesBetween Y Z) :
    periodCount (fixedShell Y Z p) (p * shellModulus Y Z) = (shellModulus Y Z).totient := by
  classical
  let L := shellModulus Y Z
  have pp := (mem_filter.mp hp).2
  have he : (range (p*L)).filter (fixedShell Y Z p) =
      ((range L).filter L.Coprime).image (p * ·) := by
    ext n
    constructor
    · intro h
      obtain ⟨hn, hf⟩ := mem_filter.mp h
      obtain ⟨m, rfl⟩ := hf.1
      have hm : m < L := by
        by_contra! hle
        exact (not_le_of_gt (mem_range.mp hn)) (Nat.mul_le_mul_left p hle)
      exact mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_range.mpr hm,
        (fixedShell_mul_iff hp m).mp hf⟩, rfl⟩
    · intro h
      obtain ⟨m, hm, rfl⟩ := mem_image.mp h
      obtain ⟨hl,hc⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hl) pp.pos),
        (fixedShell_mul_iff hp m).mpr hc⟩
  change ((range (p*L)).filter (fixedShell Y Z p)).card = L.totient
  rw [he, card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left pp.pos h)]
  exact (Nat.totient_eq_card_coprime L).symm

theorem fixedShell_periodMean {Y Z p : ℕ} (hp : p ∈ primesBetween Y Z) :
    periodMean (fixedShell Y Z p) (p * shellModulus Y Z) = emptyShellWeight Y Z / (p : ℝ) := by
  rw [periodMean, fixedShell_periodCount hp, Nat.cast_mul, ← totient_shellModulus_div_eq_weight,
    div_div, mul_comm (p : ℝ)]

private theorem eligible_shell {Y U V Z p : ℕ} (hYU : Y ≤ U) (hVZ : V ≤ Z)
    (hp : p ∈ primesBetween U V) : p ∈ primesBetween Y Z := by
  obtain ⟨hr, pp⟩ := mem_filter.mp hp
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hr
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt hYU lo, hi.trans hVZ⟩,pp⟩

theorem tendsto_inter_shellOne {P : ℕ → Prop} {m Y U V Z : ℕ}
    (hm : 0 < m) (hp : Function.Periodic P m) (hYU : Y ≤ U) (hVZ : V ≤ Z)
    (hc : ∀ p ∈ primesBetween U V, m.Coprime (p * shellModulus Y Z)) :
    Tendsto (freq (fun n => P n ∧ shellOne Y U V Z n)) atTop
      (𝓝 (periodMean P m * (emptyShellWeight Y Z * reciprocalMass U V))) := by
  classical
  let F (p n : ℕ) := P n ∧ fixedShell Y Z p n
  let w (p : ℕ) := periodMean P m * (emptyShellWeight Y Z / (p : ℝ))
  have hdis : DisjointOnPos (primesBetween U V) F := by
    intro p hps q hqs hpq n _ hpn hqn
    exact hpn.2.2.2 q (eligible_shell hYU hVZ hqs) hpq.symm hqn.2.1
  have hlim (p : ℕ) (hps : p ∈ primesBetween U V) : Tendsto (freq (F p)) atTop (𝓝 (w p)) := by
    have hh := eligible_shell hYU hVZ hps
    have hpos := (mem_filter.mp hps).2.pos
    simpa only [F, w, fixedShell_periodMean hh] using
      (A071324.CRT.tendsto_freq_inter hm (Nat.mul_pos hpos (shellModulus_pos Y Z))
        hp (fixedShell_periodic hh) (hc p hps))
  have h := tendsto_freq_finiteUnion (primesBetween U V) F w hdis hlim
  have hfun : (fun n => P n ∧ shellOne Y U V Z n) = finiteUnion (primesBetween U V) F := by
    funext n
    apply propext
    constructor
    · rintro ⟨hP,p,hp',hfix⟩
      exact ⟨p,hp',hP,hfix⟩
    · rintro ⟨p,hp',hP,hfix⟩
      exact ⟨hP,p,hp',hfix⟩
  have hw : (∑ p ∈ primesBetween U V, w p) =
      periodMean P m * (emptyShellWeight Y Z * reciprocalMass U V) := by
    simp [w, reciprocalMass, Finset.mul_sum, div_eq_mul_inv, mul_assoc]
  rw [hfun, ← hw]
  exact h

theorem tendsto_shellZero (Y Z : ℕ) :
    Tendsto (freq (shellZero Y Z)) atTop (𝓝 (emptyShellWeight Y Z)) := by
  simpa only [shellZero_periodMean] using
    tendsto_freq_periodic (shellModulus_pos Y Z) (shellZero_periodic Y Z)

theorem tendsto_shellOne {Y U V Z : ℕ} (hYU : Y ≤ U) (hVZ : V ≤ Z) :
    Tendsto (freq (shellOne Y U V Z)) atTop (𝓝 (emptyShellWeight Y Z * reciprocalMass U V)) := by
  have h := tendsto_inter_shellOne (P := fun _ => True) (m := 1)
    (by decide) (fun _ => rfl) hYU hVZ (fun _ _ => Nat.coprime_one_left _)
  simpa [periodMean, periodCount] using h

noncomputable def armWeight (empty : Bool) (Y U V : ℕ) : ℝ :=
  if empty then emptyShellWeight Y (32*V)
  else emptyShellWeight Y (32*V) * reciprocalMass U V

/-- Exact density of a fixed prefix valuation cell intersected with either arm. -/
theorem tendsto_selectedShell_cell (empty : Bool) (Y U V S : ℕ) (hYU : Y ≤ U) :
    Tendsto (freq (fun n => inValuationCell Y S n ∧ selectedShell empty Y U V n)) atTop
      (𝓝 (periodMean (inValuationCell Y S) (valuationCellModulus Y S) * armWeight empty Y U V)) := by
  have hm : 0 < valuationCellModulus Y S :=
    prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _
  cases empty with
  | false =>
    simp only [selectedShell, armWeight, Bool.false_eq_true, ↓reduceIte]
    apply tendsto_inter_shellOne hm (inValuationCell_periodic Y S) hYU (by omega)
    intro p hp
    obtain ⟨hi,pp⟩ := mem_filter.mp hp
    exact valuationCellModulus_coprime_prime_mul_shellModulus pp
      (lt_of_le_of_lt hYU (mem_Ioc.mp hi).1)
  | true =>
    simpa only [selectedShell, armWeight, ↓reduceIte, shellZero_periodMean] using
      A071324.CRT.tendsto_freq_inter hm (shellModulus_pos Y (32*V))
        (inValuationCell_periodic Y S) (shellZero_periodic Y (32*V))
        (valuationCellModulus_coprime_shellModulus Y S (32*V))

end A071324.PrimeShell

end

/- Source module: MedianAssembly.lean -/
section

/-! Connection between the finite arithmetic exclusion and the exact OEIS median
statement, with its original descending-divisor definition and strict threshold. -/

open Filter
open scoped Topology

namespace A071324

open Density PrimeShell

abbrev canonicalLevel (i : ℕ) : ℕ := i + 2

abbrev canonicalPeriod (i : ℕ) : ℕ := (canonicalLevel i).factorial

noncomputable def canonicalRadius (i : ℕ) : ℝ := 1 / (canonicalLevel i : ℝ)

noncomputable def canonicalCutoff (i n : ℕ) : ℝ := cutoff (canonicalLevel i) n

def canonicalBand (t : ℝ) (i n : ℕ) : Prop :=
  cutoffBand canonicalCutoff canonicalRadius t i n

noncomputable def canonicalBandMean (t : ℝ) (i : ℕ) : ℝ :=
  periodMean (canonicalBand t i) (canonicalPeriod i)

theorem canonicalLevel_pos (i : ℕ) : 0 < canonicalLevel i := by
  unfold canonicalLevel
  omega

theorem canonicalRadius_pos (i : ℕ) : 0 < canonicalRadius i := by
  unfold canonicalRadius
  exact div_pos zero_lt_one (by exact_mod_cast canonicalLevel_pos i)

theorem canonicalRadius_tendsto : Tendsto canonicalRadius atTop (𝓝 0) := by
  exact (tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))

theorem canonicalCutoff_periodic (i : ℕ) :
    Function.Periodic (canonicalCutoff i) (canonicalPeriod i) :=
  cutoff_periodic (canonicalLevel i)

theorem canonicalCutoff_error (i n : ℕ) (hn : 0 < n) :
    |normalizedValue n - canonicalCutoff i n| ≤ canonicalRadius i :=
  cutoff_error (canonicalLevel_pos i) hn

theorem canonical_periodicApprox : PeriodicApprox normalizedValue := by
  intro ε hε
  obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp canonicalRadius_tendsto ε hε).exists
  have hr : canonicalRadius i < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos (canonicalRadius_pos i)] using hi
  exact ⟨canonicalPeriod i, Nat.factorial_pos _, canonicalCutoff i, canonicalCutoff_periodic i,
    fun n hn => (canonicalCutoff_error i n hn).trans_lt hr⟩

/-- The outstanding, concrete arithmetic condition is the separated positive-density
subcell in each large band of the canonical reciprocal-divisor cutoff. -/
theorem median_of_canonical_bandExclusion
    (hx : BandExclusion normalizedValue canonicalBand canonicalBandMean) :
    MedianConjecture := by
  have hsmall : SmallBands normalizedValue :=
    smallBands_of_periodic_cutoff_exclusion normalizedValue canonicalCutoff canonicalRadius
      canonicalPeriod canonicalRadius_pos canonicalRadius_tendsto
      (fun i => Nat.factorial_pos _) canonicalCutoff_periodic canonicalCutoff_error hx
  obtain ⟨t, ht⟩ := median_of_periodicApprox_smallBands normalizedValue canonical_periodicApprox
    hsmall (1 / 2) 1 (by norm_num) (fun n hn => normalized_bounds hn)
  exact ⟨t, ht⟩

end A071324

end

/- Source module: ConcreteBandExclusion.lean -/
section

/-! The arithmetic lower bound for the excluded fraction of a canonical cutoff band. -/

open Filter
open scoped Topology BigOperators

namespace A071324

open Density PrimeShell

/-- This result has no shell, distribution, or density assumptions. -/
theorem canonical_bandExclusion :
    BandExclusion normalizedValue canonicalBand canonicalBandMean := by
  classical
  apply bandExclusion_of_finite_cells
  intro t ε hε
  obtain ⟨C, hC⟩ := exists_nat_gt ((8 : ℝ) / ε)
  have hCr : (0 : ℝ) < C := lt_trans (by positivity : 0 < (8 : ℝ) / ε) hC
  have hCp : 0 < C := by exact_mod_cast hCr
  have hbad : (4 : ℝ) / C < ε / 2 := by
    have h8 := (div_lt_iff₀ hε).mp hC
    apply (div_lt_iff₀ hCr).mpr
    nlinarith
  let w₀ : ℝ := Real.exp (-2 * (2 * ((C+1 : ℕ) : ℝ) + 33))
  have hw₀ : 0 < w₀ := Real.exp_pos _
  refine ⟨w₀ / 2, by positivity, ?_⟩
  intro i hband
  let Y := canonicalLevel i
  let U := Y ^ (C+1)
  have hY : 2 ≤ Y := by dsimp [Y, canonicalLevel]; omega
  have hYpos : 0 < Y := by omega
  have hpow : 0 < Y ^ C := pow_pos hYpos _
  have hYU : Y ≤ U := by
    change Y ≤ Y ^ (C+1)
    rw [pow_succ]
    simpa only [one_mul] using (Nat.mul_le_mul_right Y (show 1 ≤ Y^C from hpow))
  have hsmallU : Y ^ C ≤ U := by
    change Y ^ C ≤ Y ^ (C+1)
    rw [pow_succ]
    simpa only [mul_one] using (Nat.mul_le_mul_left (Y^C) (show 1 ≤ Y by omega))
  obtain ⟨V, hUV, hhalf, _hone, hweight⟩ := exists_shell_with_weight Y C hY
  change U < V at hUV
  change (1 : ℝ) / 2 ≤ reciprocalMass U V at hhalf
  change w₀ ≤ emptyShellWeight Y (32 * V) at hweight
  have hV : 0 < V := by omega
  let Test := fun x : ℝ => |x - t| ≤ 2 * canonicalRadius i
  let I := goodIndices Y C Test
  let G := inValuationCell Y
  let g := fun S => periodMean (G S) (valuationCellModulus Y S)
  have hchoose (S : ℕ) (hs : S ∈ I) : ∃ b : Bool, ∀ n, 0 < n → smoothPart Y n = S →
      selectedShell b Y U V n → cutoff Y n = cutoff Y S ∧
      3 * shellUnit V ≤ |normalizedValue n - t| := by
    obtain ⟨hspos, hsb, _, _⟩ := mem_goodIndices.mp hs
    exact actual_shell_separation hV hspos hYU (hsb.trans hsmallU) t
  let arm (S : ℕ) : Bool := if hs : S ∈ I then (hchoose S hs).choose else true
  have hsep (S : ℕ) (hs : S ∈ I) : ∀ n, 0 < n → smoothPart Y n = S →
      selectedShell (arm S) Y U V n → cutoff Y n = cutoff Y S ∧
      3 * shellUnit V ≤ |normalizedValue n - t| := by
    simpa only [arm, dif_pos hs] using (hchoose S hs).choose_spec
  let E := fun S n => G S n ∧ selectedShell (arm S) Y U V n
  let e := fun S => g S * armWeight (arm S) Y U V
  refine ⟨I, G, E, g, e, 3 * shellUnit V, mul_pos (by norm_num) (shellUnit_pos hV),
    ?_, goodCells_disjoint Y C Test, ?_, ?_, ?_, ?_, ?_⟩
  · have hsum := sum_good_periodMeans_ge Y C Test hY hCp
    change canonicalBandMean t i - 4 / (C : ℝ) ≤ ∑ S ∈ I, g S at hsum
    linarith
  · intro S _
    exact tendsto_freq_valuationCell Y S
  · intro S _
    exact tendsto_selectedShell_cell (arm S) Y U V S hYU
  · intro S _
    have hg : 0 ≤ g S := by dsimp [g, periodMean]; positivity
    have hw : 0 ≤ emptyShellWeight Y (32*V) := hw₀.le.trans hweight
    have hfactor : (1 : ℝ) / 2 ≤ (if arm S then (1 : ℝ) else reciprocalMass U V) := by
      split
      · norm_num
      · exact hhalf
    have he : e S = (g S * emptyShellWeight Y (32 * V)) *
        (if arm S then (1 : ℝ) else reciprocalMass U V) := by
      cases h : arm S <;> simp [e, armWeight, h, mul_assoc]
    calc
      w₀ / 2 * g S = (g S * w₀) * ((1 : ℝ) / 2) := by ring
      _ ≤ (g S * emptyShellWeight Y (32*V)) * ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight hg) (by norm_num)
      _ ≤ (g S * emptyShellWeight Y (32 * V)) *
          (if arm S then (1 : ℝ) else reciprocalMass U V) :=
        mul_le_mul_of_nonneg_left hfactor (mul_nonneg hg hw)
      _ = e S := he.symm
  · intro S hs n hn hG
    exact goodCell_subset_band hs hn hG
  · intro S hs n hn hE
    have hfixed : smoothPart Y S = S := (mem_goodIndices.mp hs).2.2.1
    have hsmooth := (smoothPart_eq_iff_cell hn hfixed).mpr hE.1
    exact ⟨hE.1, (hsep S hs n hn hsmooth hE.2).2⟩

end A071324

end

/- Source module: MedianProof.lean -/
section

namespace A071324

/-- A median of the normalized alternating sum of divisors in positive natural density. -/
theorem median : MedianConjecture :=
  median_of_canonical_bandExclusion canonical_bandExclusion

end A071324

end
