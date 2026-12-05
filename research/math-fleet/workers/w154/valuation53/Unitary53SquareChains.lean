import Unitary53Level23

/-! A square in a simple successor, or shared by two distinct successors,
forces a repeated odd prime other than 53. Sources of the previously known
modular witnesses are recorded in SQUARE-CHAINS.md. -/
namespace Unitary53SquareChains

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (fac_one mem_pf odd_dvd single_dvd pair_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R3
  (chain_step p_497221633 p_65537 p_2752513 p_1376257 p_983826433 p_786433 p_469762049)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R3_H1_R1
  (prime_6279254532097)

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)

include h unique

private theorem square {p r : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (pz : p ≠ 53) (pn : p ∣ n)
    (rp : r.Prime) (r2 : r ≠ 2) (rz : r ≠ 53) (factor : r^2 ∣ p+1) : False := by
  have pm := mem_pf h.2.ne' pp pn
  have form := single_dvd h pm
  rw [fac_one h.2.ne' unique pm p2 pz, pow_one, Nat.add_comm 1] at form
  have cop := ((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2
  exact rz ((unique r).mp ⟨rp, r2, odd_dvd cop (factor.trans form)⟩)

private theorem collision {p q r : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (pz : p ≠ 53) (pn : p ∣ n)
    (qp : q.Prime) (q2 : q ≠ 2) (qz : q ≠ 53) (qn : q ∣ n) (different : p ≠ q)
    (rp : r.Prime) (r2 : r ≠ 2) (rz : r ≠ 53) (dp : r ∣ p+1) (dq : r ∣ q+1) : False := by
  have pm := mem_pf h.2.ne' pp pn
  have qm := mem_pf h.2.ne' qp qn
  have form := pair_dvd h pm qm different
  rw [fac_one h.2.ne' unique pm p2 pz, fac_one h.2.ne' unique qm q2 qz, pow_one, pow_one] at form
  have both : r^2 ∣ (1+p)*(1+q) := by
    simpa only [sq, Nat.add_comm 1] using mul_dvd_mul dp dq
  have cop := ((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2
  exact rz ((unique r).mp ⟨rp, r2, odd_dvd cop (both.trans form)⟩)

private theorem seed {k q : ℕ} (level : n.factorization 53 % (2*2^k) = 2^k)
    (qp : q.Prime) (q2 : q ≠ 2) (cert : q ∣ 53^(2^k)+1) : q ∣ n := by
  have r : 53 ∣ n := (by decide : 53 ∣ 53^2).trans ((unique 53).mpr rfl).2.2
  have form := single_dvd h (mem_pf h.2.ne' (by decide : Nat.Prime 53) r)
  exact odd_dvd ((Nat.coprime_primes qp Nat.prime_two).mpr q2)
    ((cert.trans (Repeated53Levels.pow53_dvd level)).trans form)

/-- None of the twenty levels is possible when 53 is the only repeated odd prime. -/
theorem twenty_exclusions :
    ∀ k ∈ ([12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 29, 32, 34, 36, 38, 40, 43, 45, 49] : List ℕ),
      n.factorization 53 % (2*2^k) ≠ 2^k := by
  intro k member level
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Level 12.
    have h6279254532097 : 6279254532097 ∣ n := seed h unique level prime_6279254532097 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^12) 6279254532097 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h6761 : 6761 ∣ n := chain_step h unique prime_6279254532097 (by decide) (by decide) h6279254532097
      (by norm_num) (by decide) (by decide)
    exact square h unique (by norm_num) (by decide) (by decide) h6761
      (r := 7) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 13.
    have h497221633 : 497221633 ∣ n := seed h unique level p_497221633 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^13) 497221633 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h13 : 13 ∣ n := chain_step h unique p_497221633 (by decide) (by decide) h497221633
      (by norm_num) (by decide) (by decide)
    exact collision h unique p_497221633 (by decide) (by decide) h497221633
      (by norm_num) (by decide) (by decide) h13 (by decide)
      (r := 7) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · -- Level 14.
    have h65537 : 65537 ∣ n := seed h unique level p_65537 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^14) 65537 16
        (by norm_num) (by norm_num) (by decide +kernel))
    exact square h unique p_65537 (by decide) (by decide) h65537
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 15.
    have h2752513 : 2752513 ∣ n := seed h unique level p_2752513 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^15) 2752513 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h1376257 : 1376257 ∣ n := chain_step h unique p_2752513 (by decide) (by decide) h2752513
      p_1376257 (by decide) (by decide)
    have h13 : 13 ∣ n := chain_step h unique p_1376257 (by decide) (by decide) h1376257
      (by norm_num) (by decide) (by decide)
    have h1231 : 1231 ∣ n := chain_step h unique p_1376257 (by decide) (by decide) h1376257
      (by norm_num) (by decide) (by decide)
    exact collision h unique (by norm_num) (by decide) (by decide) h13
      (by norm_num) (by decide) (by decide) h1231 (by decide)
      (r := 7) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · -- Level 16.
    have h983826433 : 983826433 ∣ n := seed h unique level p_983826433 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^16) 983826433 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h173 : 173 ∣ n := chain_step h unique p_983826433 (by decide) (by decide) h983826433
      (by norm_num) (by decide) (by decide)
    have h29 : 29 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h173
      (by norm_num) (by decide) (by decide)
    exact collision h unique (by norm_num) (by decide) (by decide) h173
      (by norm_num) (by decide) (by decide) h29 (by decide)
      (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · -- Level 17.
    have h786433 : 786433 ∣ n := seed h unique level p_786433 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^17) 786433 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h35747 : 35747 ∣ n := chain_step h unique p_786433 (by decide) (by decide) h786433
      (by norm_num) (by decide) (by decide)
    exact square h unique (by norm_num) (by decide) (by decide) h35747
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 19.
    have h78137786369 : 78137786369 ∣ n := seed h unique level Repeated53Levels.prime_78137786369 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^19) 78137786369 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h5 : 5 ∣ n := chain_step h unique Repeated53Levels.prime_78137786369 (by decide) (by decide) h78137786369
      (by norm_num) (by decide) (by decide)
    exact collision h unique Repeated53Levels.prime_78137786369 (by decide) (by decide) h78137786369
      (by norm_num) (by decide) (by decide) h5 (by decide)
      (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · -- Level 20.
    have h815611772929 : 815611772929 ∣ n := seed h unique level Repeated53Levels.prime_815611772929 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^20) 815611772929 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h3169 : 3169 ∣ n := chain_step h unique Repeated53Levels.prime_815611772929 (by decide) (by decide) h815611772929
      (by norm_num) (by decide) (by decide)
    exact collision h unique Repeated53Levels.prime_815611772929 (by decide) (by decide) h815611772929
      (by norm_num) (by decide) (by decide) h3169 (by decide)
      (r := 5) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · -- Level 21.
    have h534639542273 : 534639542273 ∣ n := seed h unique level Repeated53Levels.prime_534639542273 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^21) 534639542273 16
        (by norm_num) (by norm_num) (by decide +kernel))
    exact square h unique Repeated53Levels.prime_534639542273 (by decide) (by decide) h534639542273
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 22.
    have h469762049 : 469762049 ∣ n := seed h unique level p_469762049 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^22) 469762049 16
        (by norm_num) (by norm_num) (by decide +kernel))
    exact square h unique p_469762049 (by decide) (by decide) h469762049
      (r := 5) (by norm_num) (by decide) (by decide) (by decide)
  · exact Unitary53Level23.excludes_twenty_three h unique level
  · -- Level 29.
    have h75161927681 : 75161927681 ∣ n := seed h unique level Repeated53Levels.prime_75161927681 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^29) 75161927681 16
        (by norm_num) (by norm_num) (by decide +kernel))
    exact square h unique Repeated53Levels.prime_75161927681 (by decide) (by decide) h75161927681
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 32.
    have h3221225472001 : 3221225472001 ∣ n := seed h unique level Repeated53Levels.prime_3221225472001 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^32) 3221225472001 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h1610612736001 : 1610612736001 ∣ n := chain_step h unique Repeated53Levels.prime_3221225472001 (by decide) (by decide) h3221225472001
      Repeated53Levels.prime_1610612736001 (by decide) (by decide)
    have h7963 : 7963 ∣ n := chain_step h unique Repeated53Levels.prime_1610612736001 (by decide) (by decide) h1610612736001
      (by norm_num) (by decide) (by decide)
    have h181 : 181 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h7963
      (by norm_num) (by decide) (by decide)
    have h13 : 13 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h181
      (by norm_num) (by decide) (by decide)
    exact collision h unique (by norm_num) (by decide) (by decide) h181
      (by norm_num) (by decide) (by decide) h13 (by decide)
      (r := 7) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · -- Level 34.
    have h12232066859009 : 12232066859009 ∣ n := seed h unique level Repeated53Levels.prime_12232066859009 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^34) 12232066859009 16
        (by norm_num) (by norm_num) (by decide +kernel))
    exact square h unique Repeated53Levels.prime_12232066859009 (by decide) (by decide) h12232066859009
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 36.
    have h2754276627578881 : 2754276627578881 ∣ n := seed h unique level Repeated53Levels.prime_2754276627578881 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^36) 2754276627578881 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h2099 : 2099 ∣ n := chain_step h unique Repeated53Levels.prime_2754276627578881 (by decide) (by decide) h2754276627578881
      (by norm_num) (by decide) (by decide)
    exact square h unique (by norm_num) (by decide) (by decide) h2099
      (r := 5) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 38.
    have h425583017960931329 : 425583017960931329 ∣ n := seed h unique level Repeated53Levels.prime_425583017960931329 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^38) 425583017960931329 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h60209 : 60209 ∣ n := chain_step h unique Repeated53Levels.prime_425583017960931329 (by decide) (by decide) h425583017960931329
      (by norm_num) (by decide) (by decide)
    exact square h unique (by norm_num) (by decide) (by decide) h60209
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 40.
    have h6597069766657 : 6597069766657 ∣ n := seed h unique level Repeated53Levels.prime_6597069766657 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^40) 6597069766657 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h10243 : 10243 ∣ n := chain_step h unique Repeated53Levels.prime_6597069766657 (by decide) (by decide) h6597069766657
      (by norm_num) (by decide) (by decide)
    have h197 : 197 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h10243
      (by norm_num) (by decide) (by decide)
    exact square h unique (by norm_num) (by decide) (by decide) h197
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 43.
    have h7664123811180052481 : 7664123811180052481 ∣ n := seed h unique level Repeated53Levels.prime_7664123811180052481 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^43) 7664123811180052481 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h19 : 19 ∣ n := chain_step h unique Repeated53Levels.prime_7664123811180052481 (by decide) (by decide) h7664123811180052481
      (by norm_num) (by decide) (by decide)
    have h5 : 5 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h19
      (by norm_num) (by decide) (by decide)
    exact collision h unique Repeated53Levels.prime_7664123811180052481 (by decide) (by decide) h7664123811180052481
      (by norm_num) (by decide) (by decide) h5 (by decide)
      (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · -- Level 45.
    have h50524758319562753 : 50524758319562753 ∣ n := seed h unique level Repeated53Levels.prime_50524758319562753 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^45) 50524758319562753 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h467 : 467 ∣ n := chain_step h unique Repeated53Levels.prime_50524758319562753 (by decide) (by decide) h50524758319562753
      (by norm_num) (by decide) (by decide)
    exact square h unique (by norm_num) (by decide) (by decide) h467
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 49.
    have h1449033180106457089 : 1449033180106457089 ∣ n := seed h unique level Repeated53Levels.prime_1449033180106457089 (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 53 (2^49) 1449033180106457089 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h1097 : 1097 ∣ n := chain_step h unique Repeated53Levels.prime_1449033180106457089 (by decide) (by decide) h1449033180106457089
      (by norm_num) (by decide) (by decide)
    exact square h unique (by norm_num) (by decide) (by decide) h1097
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)

/-- The first remaining level beyond 12 is 18, and the next is at least 24.
This implication imposes no congruence on the exponent at 2 or on other primes. -/
theorem eighteen_or_at_least_twenty_four (multiple : 4096 ∣ n.factorization 53) :
    n.factorization 53 % 524288 = 262144 ∨ 16777216 ∣ n.factorization 53 := by
  have excludes := twenty_exclusions h unique
  have h12 : n.factorization 53 % 8192 ≠ 4096 := excludes 12 (by decide)
  have h13 : n.factorization 53 % 16384 ≠ 8192 := excludes 13 (by decide)
  have h14 : n.factorization 53 % 32768 ≠ 16384 := excludes 14 (by decide)
  have h15 : n.factorization 53 % 65536 ≠ 32768 := excludes 15 (by decide)
  have h16 : n.factorization 53 % 131072 ≠ 65536 := excludes 16 (by decide)
  have h17 : n.factorization 53 % 262144 ≠ 131072 := excludes 17 (by decide)
  have h19 : n.factorization 53 % 1048576 ≠ 524288 := excludes 19 (by decide)
  have h20 : n.factorization 53 % 2097152 ≠ 1048576 := excludes 20 (by decide)
  have h21 : n.factorization 53 % 4194304 ≠ 2097152 := excludes 21 (by decide)
  have h22 : n.factorization 53 % 8388608 ≠ 4194304 := excludes 22 (by decide)
  have h23 : n.factorization 53 % 16777216 ≠ 8388608 := excludes 23 (by decide)
  have d13 : 8192 ∣ n.factorization 53 := by
    clear * - multiple h12
    omega
  have d14 : 16384 ∣ n.factorization 53 := by
    clear * - d13 h13
    omega
  have d15 : 32768 ∣ n.factorization 53 := by
    clear * - d14 h14
    omega
  have d16 : 65536 ∣ n.factorization 53 := by
    clear * - d15 h15
    omega
  have d17 : 131072 ∣ n.factorization 53 := by
    clear * - d16 h16
    omega
  have d18 : 262144 ∣ n.factorization 53 := by
    clear * - d17 h17
    omega
  by_cases d19 : 524288 ∣ n.factorization 53
  · right
    have d20 : 1048576 ∣ n.factorization 53 := by
      clear * - d19 h19
      omega
    have d21 : 2097152 ∣ n.factorization 53 := by
      clear * - d20 h20
      omega
    have d22 : 4194304 ∣ n.factorization 53 := by
      clear * - d21 h21
      omega
    have d23 : 8388608 ∣ n.factorization 53 := by
      clear * - d22 h22
      omega
    have d24 : 16777216 ∣ n.factorization 53 := by
      clear * - d23 h23
      omega
    exact d24
  · left
    clear * - d18 d19
    omega

end Unitary53SquareChains
