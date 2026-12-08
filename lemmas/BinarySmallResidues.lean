import BinaryResidualTripleExclusions

namespace BinarySmallResidues

-- The ordinary source and collision lemmas are the ones used for the residual multiplicity exclusions.
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1 (mem_pf odd_dvd single_dvd pair_dvd)

private abbrev Supported (n : ℕ) (S : ℕ → Prop) := ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → S q
private abbrev C (n q : ℕ) := 1 + q ^ n.factorization q

private theorem simple {n q : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n S) (mem : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : ¬ S q) :
    n.factorization q = 1 := by
  have pr := Nat.prime_of_mem_primeFactors mem
  have pos := (pr.dvd_iff_one_le_factorization h.2.ne').mp (Nat.dvd_of_mem_primeFactors mem)
  by_contra ne
  exact qz (only q pr q2 ((pr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)))

private theorem source {n m d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (dm : d ∣ m)
    (pq : q.Prime) (q2 : q ≠ 2) (seed : q ∣ 2^(2*d)+1) : q ∈ n.primeFactors := by
  obtain ⟨u, eq⟩ := dm
  have ou : Odd u := (Nat.odd_mul.mp (show Odd (d*u) by rwa [← eq])).2
  have positive : 0 < m := by obtain ⟨v, hv⟩ := om; omega
  have hf : n.factorization 2 = (2*d)*u := by
    rw [hb, eq, Nat.mul_assoc]
  have div2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by
    rw [hb]
    omega)
  have value := single_dvd h (mem_pf h.2.ne' Nat.prime_two div2)
  rw [Nat.add_comm 1] at value
  have lift := Odd.nat_add_dvd_pow_add_pow (2^(2*d)) 1 ou
  rw [one_pow, ← pow_mul, ← hf] at lift
  exact mem_pf h.2.ne' pq (odd_dvd ((Nat.coprime_primes pq Nat.prime_two).mpr q2)
    ((seed.trans lift).trans value))

private theorem edge {n q r : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n S) (qm : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : ¬ S q)
    (divisor : r ∣ q+1) : r ∣ C n q := by
  simpa only [C, simple h only qm q2 qz, pow_one, Nat.add_comm 1] using divisor

private theorem collide {n q s r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (sm : s ∈ n.primeFactors) (qs : q ≠ s) (pr : r.Prime)
    (r2 : r ≠ 2) (left : r ∣ C n q) (right : r ∣ C n s) : r^2 ∣ n := by
  apply odd_dvd (((Nat.coprime_primes pr Nat.prime_two).mpr r2).pow_left 2)
  rw [sq]
  exact (mul_dvd_mul left right).trans (pair_dvd h qm sm qs)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

private abbrev exceptional (r : ℕ) : Prop := r = 23 ∨ r = 41 ∨ r = 53 ∨ r = 97

private theorem excludes_of_seed {n m d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m)
    (pq : q.Prime) (q2 : q ≠ 2) (q5 : q ≠ 5) (ordinary : ¬ exceptional q)
    (res : 3 ∣ q+1) (seed : q ∣ 2^(2*d)+1) : ¬ d ∣ m := by
  intro hd
  have mq := source h hb om hd pq q2 seed
  have m5 : 5 ∈ n.primeFactors :=
    source (d := 1) h hb om (one_dvd m) (by norm_num : Nat.Prime 5) (by decide) (by decide)
  have sqr : 3^2 ∣ n := collide h mq m5 q5 Nat.prime_three (by decide)
    (edge h only mq q2 ordinary res)
    (edge h only m5 (by decide) (by decide : ¬ exceptional 5) (by decide))
  exact (by decide : ¬ exceptional 3) (only 3 Nat.prime_three (by decide) sqr)

-- From the corresponding modulus-three lemma of the registered ancestor.
private theorem o25_list_prod_mod_three_eq_one : ∀ l : List ℕ, (∀ p ∈ l, p % 3 = 1) → l.prod % 3 = 1
  | [], _ => by simp
  | p :: l, h => by
    have hp := h p (by simp)
    have hl := o25_list_prod_mod_three_eq_one l (fun q hq => h q (by simp [hq]))
    rw [List.prod_cons, Nat.mul_mod, hp, hl]

-- From the corresponding modulus-three lemma of the registered ancestor.
private theorem o25_exists_prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  by_contra hcon
  push Not at hcon
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have key := o25_list_prod_mod_three_eq_one n.primeFactorsList (fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    have h2 := hcon p hpp hd
    have h0 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hd
      omega
    omega)
  rw [Nat.prod_primeFactorsList hn0] at key
  omega


/-- A binary source congruent to two modulo three would supply a second three. -/
theorem no_seed_two_mod_three {n m d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ r : ℕ, r.Prime → r ≠ 2 → r^2 ∣ n → r=23 ∨ r=41 ∨ r=53 ∨ r=97)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : d ∣ m)
    (pq : q.Prime) (q2 : q ≠ 2) (q5 : q ≠ 5)
    (ordinary : ¬ (q=23 ∨ q=41 ∨ q=53 ∨ q=97)) (res : 3 ∣ q+1)
    (seed : q ∣ 2^(2*d)+1) : False :=
  excludes_of_seed h only hb om pq q2 q5 ordinary res seed hd

private theorem composite_seed {n m d F : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m)
    (hF : F ∣ 2^(2*d)+1) (res : F % 3 = 2)
    (cop : Nat.Coprime F (2*5*23*41*53*97)) : ¬ d ∣ m := by
  obtain ⟨q, pq, qF, q3⟩ := o25_exists_prime_two_mod_three res
  have avoid : ¬ q ∣ 2*5*23*41*53*97 := by
    intro hd
    have hg := Nat.dvd_gcd qF hd
    rw [Nat.coprime_iff_gcd_eq_one.mp cop] at hg
    exact pq.ne_one (Nat.dvd_one.mp hg)
  have q2 : q ≠ 2 := by rintro rfl; exact avoid (by decide)
  have q5 : q ≠ 5 := by rintro rfl; exact avoid (by decide)
  have ordinary : ¬ exceptional q := by
    rintro (rfl | rfl | rfl | rfl) <;> exact avoid (by decide)
  exact excludes_of_seed h only hb om pq q2 q5 ordinary (by omega) (qF.trans hF)

private theorem mem_two {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) : 2 ∈ n.primeFactors := by
  have pos : 0 < m := by obtain ⟨v, eq⟩ := om; omega
  exact mem_pf h.2.ne' Nat.prime_two
    ((Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by omega))

private theorem binary_part {n m d : ℕ} (hb : n.factorization 2 = 2*m)
    (om : Odd m) (dm : d ∣ m) : 2^(2*d)+1 ∣ C n 2 := by
  obtain ⟨u, eq⟩ := dm
  have ou : Odd u := (Nat.odd_mul.mp (show Odd (d*u) by rwa [← eq])).2
  have hf : n.factorization 2 = (2*d)*u := by rw [hb, eq, Nat.mul_assoc]
  have lift := Odd.nat_add_dvd_pow_add_pow (2^(2*d)) 1 ou
  rw [one_pow, ← pow_mul, ← hf] at lift
  simpa only [C, Nat.add_comm 1] using lift

private theorem child {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (qm : q ∈ n.primeFactors) (q2 : q ≠ 2)
    (ordinary : ¬ exceptional q) (pr : r.Prime) (r2 : r ≠ 2) (hr : r ∣ q+1) :
    r ∈ n.primeFactors := by
  exact mem_pf h.2.ne' pr (odd_dvd ((Nat.coprime_primes pr Nat.prime_two).mpr r2)
    ((edge h only qm q2 ordinary hr).trans (single_dvd h qm)))

private theorem no_second_five {n m q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m)
    (qm : q ∈ n.primeFactors) (q2 : q ≠ 2) (ordinary : ¬ exceptional q)
    (hr : 5 ∣ q+1) : False := by
  have tb : 5 ∣ C n 2 :=
    (show 5 ∣ 2^(2*1)+1 by decide).trans (binary_part hb om (one_dvd m))
  have sqr := collide h qm (mem_two h hb om) q2 (by decide : Nat.Prime 5) (by decide)
    (edge h only qm q2 ordinary hr) tb
  exact (by decide : ¬ exceptional 5) (only 5 (by decide) (by decide) sqr)

private theorem no_five {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m)
    (hd : 5 ∣ m) : False := by
  have tb : 5^2 ∣ C n 2 :=
    (show 5^2 ∣ 2^(2*5)+1 by decide).trans (binary_part hb om hd)
  have sqr : 5^2 ∣ n := odd_dvd (by decide : Nat.Coprime (5^2) 2)
    (tb.trans (single_dvd h (mem_two h hb om)))
  exact (by decide : ¬ exceptional 5) (only 5 (by decide) (by decide) sqr)

private def witness : ℕ → ℕ
  | 7 => 29
  | 13 => 1613
  | 17 => 137
  | 23 => 1013
  | 29 => 536903681
  | 31 => 8681
  | 37 => 149
  | 41 => 10169
  | 43 => 173
  | 47 => 3761
  | 53 => 586477649
  | 59 => 1181
  | 61 => 1709
  | 67 => 269
  | 71 => 569
  | 73 => 293
  | 79 => 317
  | 97 => 389
  | 101 => 809
  | 103 => 41201
  | 107 => 857
  | 109 => 5669
  | 127 => 509
  | _ => 1

private theorem witness_checked : ∀ i : Fin 128, i.val.Prime → i.val ≠ 2 → i.val ≠ 3 → i.val ≠ 5 → i.val ≠ 11 → i.val ≠ 19 → i.val ≠ 83 → i.val ≠ 89 → i.val ≠ 113 →
    (witness i.val ∣ 2^(2*i.val)+1) ∧ witness i.val % 3 = 2 ∧
      Nat.Coprime (witness i.val) (2*5*23*41*53*97) := by
  intro i hp h2 h3 h5 h11 h19 h83 h89 h113
  have table : (List.range 128).all (fun x =>
      decide (x.minFac ≠ x) || ([0,1,2,3,5,11,19,83,89,113] : List ℕ).contains x ||
      decide (witness x ∣ 2^(2*x)+1 ∧ witness x % 3 = 2 ∧ Nat.Coprime (witness x) (2*5*23*41*53*97))) = true := by
    decide +kernel
  have ok := List.all_eq_true.mp table i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.or_eq_true_iff, decide_eq_true_eq, List.contains_iff_mem, or_assoc] at ok
  rcases ok with composite | special | result
  · exact (composite hp.minFac_eq).elim
  · have lb := hp.two_le
    simp only [List.mem_cons, List.not_mem_nil, or_false] at special
    omega
  · exact result


private theorem exclude11 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : 11 ∣ m) : False := by
  have root : 397 ∈ n.primeFactors := source (d := 11) (q := 397) h hb om hd (by norm_num) (by decide) (by decide +kernel)
  have leaf : 199 ∈ n.primeFactors := child (q := 397) (r := 199) h only root (by decide) (by decide) (by norm_num) (by decide) (by decide)
  exact no_second_five h only hb om leaf (by decide) (by decide) (by decide)


private theorem exclude19 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : 19 ∣ m) : False := by
  have root : 229 ∈ n.primeFactors := source (d := 19) (q := 229) h hb om hd (by norm_num) (by decide) (by decide +kernel)
  exact no_second_five h only hb om root (by decide) (by decide) (by decide)


private theorem exclude83 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : 83 ∣ m) : False := by
  have root : 997 ∈ n.primeFactors := source (d := 83) (q := 997) h hb om hd (by norm_num) (by decide) (by decide +kernel)
  have leaf : 499 ∈ n.primeFactors := child (q := 997) (r := 499) h only root (by decide) (by decide) (by norm_num) (by decide) (by decide)
  exact no_second_five h only hb om leaf (by decide) (by decide) (by decide)


private theorem exclude89 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : 89 ∣ m) : False := by
  have root : 1069 ∈ n.primeFactors := source (d := 89) (q := 1069) h hb om hd (by norm_num) (by decide) (by decide +kernel)
  exact no_second_five h only hb om root (by decide) (by decide) (by decide)


private theorem exclude113 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : 113 ∣ m) : False := by
  have root : 58309 ∈ n.primeFactors := source (d := 113) (q := 58309) h hb om hd (by norm_num) (by decide) (by decide +kernel)
  exact no_second_five h only hb om root (by decide) (by decide) (by decide)


/-- Under four-prime repeated support, three is the only possible prime divisor
of the odd binary half-exponent through 127. -/
theorem small_prime_eq_three {n m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → q=23 ∨ q=41 ∨ q=53 ∨ q=97)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (hp : r.Prime) (hd : r ∣ m)
    (hle : r ≤ 127) : r = 3 := by
  by_cases h2 : r = 2
  · subst r
    obtain ⟨v, hv⟩ := om
    omega
  by_cases h3 : r = 3
  · exact h3
  by_cases h5 : r = 5
  · subst r
    exact (no_five h only hb om hd).elim
  by_cases h11 : r = 11
  · subst r
    exact (exclude11 h only hb om hd).elim
  by_cases h19 : r = 19
  · subst r
    exact (exclude19 h only hb om hd).elim
  by_cases h83 : r = 83
  · subst r
    exact (exclude83 h only hb om hd).elim
  by_cases h89 : r = 89
  · subst r
    exact (exclude89 h only hb om hd).elim
  by_cases h113 : r = 113
  · subst r
    exact (exclude113 h only hb om hd).elim
  obtain ⟨dvd, res, cop⟩ := witness_checked ⟨r, by omega⟩ hp h2 h3 h5 h11 h19 h83 h89 h113
  exact (composite_seed (d := r) (F := witness r) h only hb om dvd res cop hd).elim


theorem no_bad_prime_le127 {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → q=23 ∨ q=41 ∨ q=53 ∨ q=97)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (hp : p.Prime) (hd : p ∣ m)
    (hle : p ≤ 127) (bad : p%8 = 5 ∨ p%8 = 7) : False := by
  have eq := small_prime_eq_three h only hb om hp hd hle
  omega

/-- A prime factor of the cofactor remaining after either residual prime
is removed exceeds 127, without requiring that the repeated odd prime be unique. -/
theorem cofactor_prime_gt_127 {n m p k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → q=23 ∨ q=41 ∨ q=53 ∨ q=97)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (hp : p = 2657 ∨ p = 3761)
    (hm : m = p*k) (hr : r.Prime) (hd : r ∣ k) : 127 < r := by
  by_contra! le
  have drm : r ∣ m := by rw [hm]; exact hd.trans (dvd_mul_left k p)
  have eq := small_prime_eq_three h only hb om hr drm le
  subst r
  obtain ⟨a, ha⟩ := hd
  rcases hp with rfl | rfl
  · apply BinaryResidualTripleExclusions.excludes_7971_of_support (S := exceptional) h only hb om (by decide)
    exact ⟨a, by rw [hm, ha]; omega⟩
  · apply BinaryResidualTripleExclusions.excludes_11283_of_support (S := exceptional) h only hb om (by decide)
    exact ⟨a, by rw [hm, ha]; omega⟩

end BinarySmallResidues
