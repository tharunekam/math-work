import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace OMA.W35
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

-- Reachability comes from the forest identity.  Here ordinary divisibility
-- suffices to recover closure of a component with no residual five demand.
theorem w35_closed_successor {R : Finset ℕ} {C : ℕ}
    (hr : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (hd : (∏ p ∈ R, (p+1)) ∣ 2^C * ∏ p ∈ R, p)
    {p c : ℕ} (hp : p ∈ R) (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ p+1) : c ∈ R := by
  have h := hcd.trans ((Finset.dvd_prod_of_mem (fun a : ℕ => a+1) hp).trans hd)
  rcases hc.dvd_mul.mp h with h2 | hR
  · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2))).elim
  · obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hR
    rw [(Nat.prime_dvd_prime_iff_eq hc (hr q hq).1).mp hdq]
    exact hq

theorem w35_large_mersenne_tail {d : ℕ} {R : Finset ℕ}
    (hd : 2 ≤ d) (hr : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (hbig : ∀ p ∈ R, 2^d < p)
    (hc : ∀ p ∈ R, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ R)
    (hu : ∀ c ∈ R, ∀ p ∈ R, ∀ q ∈ R, c ∣ p+1 → c ∣ q+1 → p=q)
    (hE1 : ¬ Nat.Prime (2^(d+1)-1)) (hE2 : ¬ Nat.Prime (2^(d+2)-1)) :
    (∏ p ∈ R, (1+1/(p:ℚ))) ≤ (3*(2:ℚ)^d+2)/(3*(2:ℚ)^d) := by
  classical
  obtain ⟨g, hg⟩ := exists_child (∅ : Finset ℕ)
  let β : ℕ → ℚ := fun p => ((p:ℚ)+1)/(p-1)
  let L := R.filter (fun p => g p ∉ R)
  have hsub (p : ℕ) (hp : p ∈ L) : p ∈ R := (Finset.mem_filter.mp hp).1
  have hM (p : ℕ) (hp : p ∈ L) : ∃ e : ℕ, p+1=2^e := by
    have hnot := (Finset.mem_filter.mp hp).2
    have hg1 : g p=1 := by
      by_contra h1
      have hs := (hg p).2.2.1 h1
      exact hnot (hc p (hsub p hp) _ hs.1 hs.2.1 (hg p).1)
    refine ⟨(p+1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro c hcp hcd
    by_contra h2
    simpa using (hg p).2.1 hg1 c hcp h2 hcd
  have hpath : (∏ p ∈ R, (1+1/(p:ℚ))) ≤ ∏ p ∈ L, β p := by
    refine path_bound g β R.card R rfl (fun p hp => (hr p hp).1.pos) ?_ ?_ ?_ ?_
    · intro p hp hgp
      have h := two_mul_le (hr _ hgp).1 (hr _ hgp).2 (hr _ hp).1 (hr _ hp).2 (hg p).1
      have := (hr _ hgp).1.two_le
      omega
    · intro p hp q hq hgp he
      exact hu _ hgp p hp q hq (hg p).1 (he ▸ (hg q).1)
    · intro p hp
      exact one_add_le_B (hr _ hp).1.two_le
    · intro p hp hgp
      exact B_step (hr _ hgp).1.two_le
        (two_mul_le (hr _ hgp).1 (hr _ hgp).2 (hr _ hp).1 (hr _ hp).2 (hg p).1)
  have hD : 4 ≤ (2:ℕ)^d := by
    exact le_trans (by decide : 4 ≤ 2^2) (Nat.pow_le_pow_right (by decide) hd)
  have hsep (p : ℕ) (hp : p ∈ L) (q : ℕ) (hq : q ∈ L) (hlt : p < q) : 2*p+1 ≤ q := by
    obtain ⟨e, he⟩ := hM p hp
    obtain ⟨f, hf⟩ := hM q hq
    have hef : e < f := by
      by_contra h
      have : (2:ℕ)^f ≤ 2^e := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hh : (2:ℕ)^(e+1) ≤ 2^f := Nat.pow_le_pow_right (by decide) hef
    rw [pow_succ] at hh
    omega
  have hlo (p : ℕ) (hp : p ∈ L) : 6*2^d+3 ≤ p := by
    obtain ⟨e, he⟩ := hM p hp
    have hpbig := hbig p (hsub p hp)
    have hde : d < e := by
      by_contra h
      have : (2:ℕ)^e ≤ 2^d := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hne1 : e ≠ d+1 := by
      intro h
      apply hE1
      have hval : 2^(d+1)-1=p := by rw [← h, ← he]; omega
      rw [hval]; exact (hr p (hsub p hp)).1
    have hne2 : e ≠ d+2 := by
      intro h
      apply hE2
      have hval : 2^(d+2)-1=p := by rw [← h, ← he]; omega
      rw [hval]; exact (hr p (hsub p hp)).1
    have hh : (2:ℕ)^(d+3) ≤ 2^e := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at hh
    norm_num only [Nat.reducePow] at hh
    omega
  have ht := tail_bound L.card L (6*2^d+3) rfl (by omega) hlo hsep
  refine hpath.trans (ht.trans ?_)
  push_cast
  have hpos : 0 < (2:ℚ)^d := by positivity
  apply le_of_eq
  field_simp
  <;> ring

theorem w35_gamma3_tail_gap {d m C : ℕ} {R : Finset ℕ}
    (hd : 2 ≤ d) (hm : 2*d ≤ m) (hr : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (hdiv : (∏ p ∈ R, (p+1)) ∣ 2^C * ∏ p ∈ R, p)
    (hu : ∀ c ∈ R, ∀ p ∈ R, ∀ q ∈ R, c ∣ p+1 → c ∣ q+1 → p=q)
    (hE1 : ¬ Nat.Prime (2^(d+1)-1)) (hE2 : ¬ Nat.Prime (2^(d+2)-1))
    (hR : (∏ p ∈ R, (1+1/(p:ℚ))) = ((2:ℚ)^d+1)*2^m/(2^d*(2^m+1))) : False := by
  classical
  let D : ℚ := 2^d
  let M : ℚ := 2^m
  have hD : 4 ≤ D := by
    calc (4:ℚ) = 2^2 := by norm_num
         _ ≤ (2:ℚ)^d := pow_le_pow_right₀ (by norm_num) hd
  have hDp : 0 < D := by linarith
  have hMp : 0 < M := by dsimp [M]; positivity
  have hM : D^2 ≤ M := by
    dsimp [D,M]
    rw [← pow_mul, Nat.mul_comm d 2]
    exact pow_le_pow_right₀ (by norm_num) hm
  change (∏ p ∈ R, (1+1/(p:ℚ))) = (D+1)*M/(D*(M+1)) at hR
  have hsmall : (∏ p ∈ R, (1+1/(p:ℚ))) < (D+1)/D := by
    rw [hR, div_lt_div_iff₀ (mul_pos hDp (by linarith)) hDp]
    nlinarith [sq_nonneg D]
  have hbig (p : ℕ) (hp : p ∈ R) : 2^d < p := by
    have hsing := Finset.prod_le_prod_of_subset_of_one_le (f := fun k : ℕ => 1+1/(k:ℚ))
      (Finset.singleton_subset_iff.mpr hp) (fun k _ => by positivity)
      (fun k _ _ => le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(k:ℚ)))
    simp only [Finset.prod_singleton] at hsing
    have hp0 : (0:ℚ) < p := by exact_mod_cast (hr p hp).1.pos
    have hlt := hsing.trans_lt hsmall
    rw [show 1+1/(p:ℚ) = ((p:ℚ)+1)/p by field_simp, div_lt_div_iff₀ hp0 hDp] at hlt
    have : D < (p:ℚ) := by nlinarith only [hlt]
    change (2:ℚ)^d < (p:ℚ) at this
    exact_mod_cast this
  have ht := w35_large_mersenne_tail hd hr hbig
    (fun p hp c hc hc2 hcd => w35_closed_successor hr hdiv hp hc hc2 hcd) hu hE1 hE2
  change (∏ p ∈ R, (1+1/(p:ℚ))) ≤ (3*D+2)/(3*D) at ht
  rw [hR, div_le_div_iff₀ (mul_pos hDp (by linarith)) (by positivity)] at ht
  have haux : 0 < M-3*D-2 := by nlinarith [mul_nonneg hDp.le (sub_nonneg.mpr hD)]
  nlinarith only [ht, mul_pos hDp haux]

end OMA.W35
