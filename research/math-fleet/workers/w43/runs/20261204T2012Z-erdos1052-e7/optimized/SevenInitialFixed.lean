import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
import SevenFixed

/-! Exponent-seven initial configurations adapted from @nocluetoday PR #52334,
head 437342f54bc5f1b4e2771b7175215298c7bbe742; ancestor proofs credited there.
No concrete certificate or final target theorem is included. -/

namespace SevenFixed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
set_option maxHeartbeats 1500000 in
theorem initial1 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7) (hm : 256 ≤ padicValNat 2 n)
    (hbig : padicValNat 2 n % (2*2) = 2) :
    ∃ P, Ctx (anchor := 5) P (padicValNat 2 n) ∧ St P [5, 23, 137, 547] [3] 3 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hbig ⊢

  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have h547d : 547 ∣ 1+3 ^ 7 := by decide
  have h547 := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
  have h137 := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547 (by decide)
  have h23 := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137 (by decide)
  have hseedDiv : 5 ∣ 2^m+1 :=
    (by decide : 5 ∣ 2^2+1).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hbig)
  have h5 := S2 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
  have hled : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := fun hd =>
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.budget_kernel3 hP h3P E
      (Finset.Subset.rfl) (hd.mul_left _)
  have C : Ctx (anchor := 5) P m :=
    { hP := hP
      E := by norm_num at E ⊢; exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
      led := hled
      hseed := S4 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
      hm := hm }
  refine ⟨P, C, fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · simp only [List.mem_singleton] at hy
    exact hy ▸ h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

set_option maxHeartbeats 1500000 in
theorem initial2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7) (hm : 256 ≤ padicValNat 2 n)
    (hbig : padicValNat 2 n % (2*4) = 4) :
    ∃ P, Ctx (anchor := 17) P (padicValNat 2 n) ∧ St P [17, 23, 137, 547] [3] 3 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hbig ⊢

  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have h547d : 547 ∣ 1+3 ^ 7 := by decide
  have h547 := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
  have h137 := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547 (by decide)
  have h23 := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137 (by decide)
  have hseedDiv : 17 ∣ 2^m+1 :=
    (by decide : 17 ∣ 2^4+1).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hbig)
  have h17 := S2 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
  have hled : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := fun hd =>
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.budget_kernel3 hP h3P E
      (Finset.Subset.rfl) (hd.mul_left _)
  have C : Ctx (anchor := 17) P m :=
    { hP := hP
      E := by norm_num at E ⊢; exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
      led := hled
      hseed := S4 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
      hm := hm }
  refine ⟨P, C, fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · simp only [List.mem_singleton] at hy
    exact hy ▸ h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

set_option maxHeartbeats 1500000 in
theorem initial3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7) (hm : 256 ≤ padicValNat 2 n)
    (hbig : padicValNat 2 n % (2*8) = 8) :
    ∃ P, Ctx (anchor := 257) P (padicValNat 2 n) ∧ St P [11, 43, 257, 23, 137, 547] [3] 3 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hbig ⊢

  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have h547d : 547 ∣ 1+3 ^ 7 := by decide
  have h547 := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
  have h137 := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547 (by decide)
  have h23 := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137 (by decide)
  have hseedDiv : 257 ∣ 2^m+1 :=
    (by decide : 257 ∣ 2^8+1).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hbig)
  have h257 := S2 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
  have h43 := S1 43 (by norm_num) (by norm_num) (hn3 (by norm_num)) 257 h257 (by decide)
  have h11 := S1 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) 43 h43 (by decide)
  have hled : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := fun hd =>
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.budget_kernel3 hP h3P E
      (Finset.Subset.rfl) (hd.mul_left _)
  have C : Ctx (anchor := 257) P m :=
    { hP := hP
      E := by norm_num at E ⊢; exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) h547d
      led := hled
      hseed := S4 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hseedDiv
      hm := hm }
  refine ⟨P, C, fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · simp only [List.mem_singleton] at hy
    exact hy ▸ h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end SevenFixed

#print axioms SevenFixed.initial1
#print axioms SevenFixed.initial2
#print axioms SevenFixed.initial3
