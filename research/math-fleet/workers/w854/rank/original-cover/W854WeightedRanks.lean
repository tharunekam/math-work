import W854DyadicCover

/-! Count each large prime once for each power-of-two threshold it exceeds.
The resulting upper bound uses Chebyshev's theta bound and small prime counts. -/
open scoped BigOperators

namespace W854.OriginalCover

private theorem logarithmic_mass (n d : ℕ) :
    (∑ p ∈ n.primesLE, (p^d).log2) ≤ 2*d*n := by
  have l2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have weights : (∑ p ∈ n.primesLE, ((p^d).log2:ℝ) * Real.log 2) ≤
      (d:ℝ)*Chebyshev.theta n := by
    rw [Chebyshev.theta_eq_sum_primesLE_log,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have prime := (Nat.mem_primesLE.mp hp).2
    have pp : 0 < p := prime.pos
    have hnat := Nat.log2_self_le (n:=p^d) (pow_ne_zero _ (Nat.ne_of_gt pp))
    have hreal : (2:ℝ)^((p^d).log2) ≤ (p:ℝ)^d := by exact_mod_cast hnat
    have hlog := Real.log_le_log (show 0 < (2:ℝ)^((p^d).log2) by positivity) hreal
    simpa only [Real.log_pow] using hlog
  rw [← Finset.sum_mul] at weights
  have theta := Chebyshev.theta_le_log4_mul_x (x := (n:ℝ)) (by positivity)
  have log4 : Real.log 4 = 2*Real.log 2 := by
    simpa only [Nat.cast_ofNat,show (2:ℝ)^2=4 by norm_num] using Real.log_pow (2:ℝ) 2
  rw [log4] at theta
  have scaled := mul_le_mul_of_nonneg_left theta (Nat.cast_nonneg (α:=ℝ) d)
  have compare : (∑ p ∈ n.primesLE, ((p^d).log2:ℝ))*Real.log 2 ≤
      (2*(d:ℝ)*(n:ℝ))*Real.log 2 := by nlinarith only [weights,scaled]
  have without : (∑ p ∈ n.primesLE, ((p^d).log2:ℝ)) ≤ 2*(d:ℝ)*(n:ℝ) := by
    by_contra! bad
    have positive := mul_pos (sub_pos.mpr bad) l2
    nlinarith only [positive,compare]
  exact_mod_cast without

private theorem threshold_partition (n d e : ℕ) (cut : ℕ → ℕ)
    (threshold : ∀ i < e, 2^(i+1) ≤ (cut i + 1)^d) :
    e * Nat.primeCounting n ≤ (∑ p ∈ n.primesLE, (p^d).log2) +
      ∑ i ∈ Finset.range e, Nat.primeCounting (cut i) := by
  classical
  let P := n.primesLE
  let E := Finset.range e
  have row (p : ℕ) (hp : p ∈ P) :
      e ≤ (p^d).log2 + ∑ i ∈ E, if p ≤ cut i then 1 else 0 := by
    let G := E.filter fun i => cut i < p
    have hsub : G ⊆ Finset.range ((p^d).log2) := by
      intro i hi
      obtain ⟨ie,low⟩ := Finset.mem_filter.mp hi
      have index := Finset.mem_range.mp ie
      have pos : 0 < p := ((Nat.mem_primesLE.mp hp).2).pos
      have power := (threshold i index).trans (Nat.pow_le_pow_left (by omega : cut i + 1 ≤ p) d)
      have size := (Nat.le_log2 (pow_ne_zero d (Nat.ne_of_gt pos))).mpr power
      exact Finset.mem_range.mpr (by omega)
    have card := Finset.card_le_card hsub
    rw [Finset.card_range] at card
    have split : e = G.card + ∑ i ∈ E, if p ≤ cut i then 1 else 0 := by
      have h := Finset.card_filter_add_card_filter_not (s:=E) (p:=fun i => cut i < p)
      simpa [G,E,Finset.sum_boole,not_lt] using h.symm
    omega
  have columns (i : ℕ) : (∑ p ∈ P, if p ≤ cut i then 1 else 0) ≤
      Nat.primeCounting (cut i) := by
    rw [Finset.sum_boole,← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨inside,small⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨small,(Nat.mem_primesLE.mp inside).2⟩
  calc
    e * Nat.primeCounting n = ∑ p ∈ P, e := by simp [P,Nat.mul_comm]
    _ ≤ ∑ p ∈ P, ((p^d).log2 + ∑ i ∈ E, if p ≤ cut i then 1 else 0) :=
      Finset.sum_le_sum row
    _ = (∑ p ∈ P,(p^d).log2) + ∑ i ∈ E, ∑ p ∈ P, if p ≤ cut i then 1 else 0 := by
      rw [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_sum fun i _ => columns i) _

theorem weighted_upper (n d e : ℕ) (cut : ℕ → ℕ)
    (threshold : ∀ i < e, 2^(i+1) ≤ (cut i + 1)^d) :
    e * Nat.primeCounting n ≤ 2*d*n + ∑ i ∈ Finset.range e, Nat.primeCounting (cut i) :=
  (threshold_partition n d e cut threshold).trans
    (Nat.add_le_add_right (logarithmic_mass n d) _)

private theorem weightedPhi : Nat.totient 30030 = 5760 := by
  have h6 : Nat.totient 6 = 2 := by decide +kernel
  have h30 : Nat.totient 30 = 8 := by
    calc Nat.totient 30 = Nat.totient 6 * Nat.totient 5 :=
           Nat.totient_mul (show Nat.Coprime 6 5 by decide)
         _ = 8 := by rw [h6, Nat.totient_prime (show Nat.Prime 5 by decide)]
  have h210 : Nat.totient 210 = 48 := by
    calc Nat.totient 210 = Nat.totient 30 * Nat.totient 7 :=
           Nat.totient_mul (show Nat.Coprime 30 7 by decide)
         _ = 48 := by rw [h30, Nat.totient_prime (show Nat.Prime 7 by decide)]
  have h2310 : Nat.totient 2310 = 480 := by
    calc Nat.totient 2310 = Nat.totient 210 * Nat.totient 11 :=
           Nat.totient_mul (show Nat.Coprime 210 11 by decide)
         _ = 480 := by rw [h210, Nat.totient_prime (show Nat.Prime 11 by decide)]
  calc Nat.totient 30030 = Nat.totient 2310 * Nat.totient 13 :=
         Nat.totient_mul (show Nat.Coprime 2310 13 by decide)
       _ = 5760 := by rw [h2310, Nat.totient_prime (show Nat.Prime 13 by decide)]


def upper30030 (n : ℕ) : ℕ :=
  if n < 30030 then n+1 else 30031+5760*((n-30030)/30030+1)

theorem rank_upper30030 (n : ℕ) : Nat.primeCounting n ≤ upper30030 n := by
  unfold upper30030
  split
  · exact Nat.count_le Nat.Prime
  · rename_i h
    have q := Nat.primeCounting_add_le (a:=30030) (k:=30030) (by decide) (le_refl _) (n-30030)
    have base : Nat.primeCounting 30030 ≤ 30031 := Nat.count_le Nat.Prime
    rw [show 30030+(n-30030)=n by omega, weightedPhi] at q
    omega

theorem power_upper (n e : ℕ) :
    e * Nat.primeCounting n ≤ 2*n +
      ∑ i ∈ Finset.range e, upper30030 (2^(i+1)-1) := by
  let B (i : ℕ) := 2^(i+1)-1
  have step := weighted_upper n 1 e B (fun i _ => by
    have positive : 0 < 2^(i+1) := Nat.pow_pos (by decide) _
    simpa only [B,pow_one] using (show 2^(i+1) ≤ 2^(i+1)-1+1 by omega))
  have ranks := Finset.sum_le_sum (s := Finset.range e) (fun i _ => rank_upper30030 (B i))
  exact (by simpa only [Nat.mul_one] using step.trans (Nat.add_le_add_left ranks _))

theorem lower_twelve {k m : ℕ} (hk : k ≤ 12) (hm : 0 < m) :
    Nat.primeCounting (argument k m) < m := by
  have step := power_upper (argument k m) 24
  have total : (∑ i ∈ Finset.range 24, upper30030 (2^(i+1)-1)) = 6732436 := by decide +kernel
  rw [total] at step
  by_cases empty : argument k m = 0
  · simpa [empty] using hm
  have inc := Nat.mul_le_mul_right (m+1322164) hk
  have bound : argument k m + 20868473 ≤ 12*(m+1322164) := by
    unfold argument at empty ⊢
    omega
  omega

end W854.OriginalCover

#print axioms W854.OriginalCover.weighted_upper
#print axioms W854.OriginalCover.power_upper
#print axioms W854.OriginalCover.lower_twelve
