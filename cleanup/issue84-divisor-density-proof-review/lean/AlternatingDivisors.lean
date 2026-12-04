import A071324Statement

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

