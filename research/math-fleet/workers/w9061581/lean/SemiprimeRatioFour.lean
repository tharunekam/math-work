import GroupBounds
import SemiprimePeriod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace A226014

theorem gcd_eq_two_of_semiprime_cycle (p q c : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p.Coprime q) (hratio : p*q = 4*c + 1) (hc : 0 < c)
    (hr : (oddStep (p*q))^[c] 1 = 1)
    (hm : ∀ k, 0 < k → k < c → (oddStep (p*q))^[k] 1 ≠ 1) :
    Nat.gcd (p-1) (q-1) = 2 := by
  have hp2 := hp.out.two_le
  have hq2 := hq.out.two_le
  have hn : 2 < p*q := by omega
  have oddFactor (r : ℕ) (hdr : r ∣ p*q) : r % 2 = 1 := by
    by_contra h
    have hb := dvd_trans (by omega : 2 ∣ r) hdr
    omega
  have hpo := oddFactor p (dvd_mul_right _ _)
  have hqo := oddFactor q (dvd_mul_left _ _)
  have nz (r : ℕ) (hr : 2 < r) : (2 : ZMod r) ≠ 0 := by
    intro h
    have ht := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 r).mp h)
    omega
  let u := ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ p*q))
  have hu : (u : ZMod (p*q)) = 2 := ZMod.coe_unitOfCoprime _ _
  haveI : NeZero (p*q) := ⟨by omega⟩
  have filter := odd_powers_card (p*q) c (by omega) (by omega) u hu hc hr hm
  have strict := odd_count_lt_order (p*q) hn u hu
  rw [filter] at strict
  let L := Nat.lcm (p-1) (q-1)
  let g := Nat.gcd (p-1) (q-1)
  have hlpos : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hpow : (2 : ZMod (p*q)) ^ L = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (semiprime_order_dvd_lcm p q 2 hpq (nz p (by omega)) (nz q (by omega)))
  have hdu : orderOf u ∣ L := by
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    change (u : ZMod (p*q)) ^ L = 1
    rwa [hu]
  have hcl := Nat.le_of_dvd hlpos hdu
  have hg4 : g < 4 := by
    by_contra hbad
    have hprod := Nat.mul_le_mul_right L (by omega : 4 ≤ g)
    change 4 * L ≤ Nat.gcd (p-1) (q-1) * Nat.lcm (p-1) (q-1) at hprod
    rw [Nat.gcd_mul_lcm] at hprod
    have hs : p*q = (p-1)*(q-1)+(p-1)+(q-1)+1 := by
      calc
        p*q = (p-1+1)*(q-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p),
          Nat.sub_add_cancel (by omega : 1 ≤ q)]
        _ = _ := by ring
    omega
  have heven : 2 ∣ g := Nat.dvd_gcd (by omega) (by omega)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  omega

/-- The registered ratio-four alternative cannot hold at a product of two distinct primes. -/
private theorem oddStep_count (n : ℕ) : oddStep n = fun t : ℕ => (t+n) / 2 ^ ((t+n).primeFactorsList.count 2) := by
  funext t
  rw [oddStep, Nat.primeFactorsList_count_eq]

theorem not_semiprime_ratio_four (p q c : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p.Coprime q) (hdec : orderOf (10 : ZMod (p*q)) ∣ p*q-1)
    (hratio : p*q = 4*c+1) (hc : 0 < c)
    (hr : (oddStep (p*q))^[c] 1 = 1)
    (hm : ∀ k, 0 < k → k < c → (oddStep (p*q))^[k] 1 ≠ 1) : False := by
  have hg := gcd_eq_two_of_semiprime_cycle p q c hpq hratio hc hr hm
  have h10 := semiprime_period_bounds p q 10 hpq hdec
  rw [hg] at h10
  have hpow := orderOf_dvd_iff_pow_eq_one.mp h10
  have hsum : (99 : ZMod (p*q)) + 1 = 1 := by
    calc
      (99 : ZMod (p*q)) + 1 = 10 ^ 2 := by norm_num
      _ = 1 := hpow
  have hd := (ZMod.natCast_eq_zero_iff 99 (p*q)).mp (add_left_cancel
    (show (1 : ZMod (p*q)) + 99 = 1 + 0 by simpa [add_comm] using hsum))
  have hsmall := Nat.le_of_dvd (by decide : 0 < 99) hd
  have possibilities : ∀ n : Fin 100, n.val ∣ 99 → n.val % 4 = 1 → 1 < n.val →
      n.val = 9 ∨ n.val = 33 := by decide
  obtain h9 | h33 := possibilities ⟨p*q, by omega⟩ hd (by change (p*q)%4 = 1; omega) (by change 1 < p*q; omega)
  · change p*q = 9 at h9
    have hc2 : c = 2 := by omega
    rw [h9, hc2] at hr
    exact (by rw [oddStep_count]; decide +kernel : (oddStep 9)^[2] 1 ≠ 1) hr
  · change p*q = 33 at h33
    have hc8 : c = 8 := by omega
    rw [h33, hc8] at hr
    exact (by rw [oddStep_count]; decide +kernel : (oddStep 33)^[8] 1 ≠ 1) hr

end A226014

#print axioms A226014.not_semiprime_ratio_four
