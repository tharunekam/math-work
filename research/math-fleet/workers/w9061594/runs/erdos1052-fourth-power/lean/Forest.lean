import Graham
import Valuation
import Weights

/-! The residual forest after removing the forced primes 41 and 7. The path argument
adapts @julianibarz's canonical PR #176524 and Graham's chain estimates. Only two
terminal chains can receive a factor 3; their weights and those of the remaining
Mersenne terminals are bounded separately. -/

namespace E1052Fourth

open Finset
open scoped BigOperators

private theorem three_dvd_odd_seed {a : ℕ} (ha : Odd a) : 3 ∣ 2^a + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ 3).mp
  push_cast
  rw [show (2 : ZMod 3) = -1 by decide, ha.neg_pow, one_pow, neg_add_cancel]

/-- The rational abundance of the residual primes for the fourth-power core. -/
theorem forest_abundance {a : ℕ} {T : Finset ℕ} (hodd : Odd a)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7)
    (hbal : (2^a+1) * (∏ p ∈ T, p+1) = 2^(a-4) * 3^3 * (∏ p ∈ T, p)) :
    (∏ p ∈ T, (1 + 1/(p:ℚ))) ≤ 16384/9765 := by
  classical
  have hprime (p : ℕ) (hp : p ∈ T) : p.Prime := (hT p hp).1
  have hN : 2^a+1 ≠ 0 := by positivity
  have h3T : 3 ∉ T := fun h => (hT 3 h).2.2.1 rfl
  have hclosed (p : ℕ) (hp : p ∈ T) (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2)
      (hr3 : r ≠ 3) (hd : r ∣ p+1) : r ∈ T := by
    by_contra hout
    have h := balance_valuation hN Nat.prime_three hr2 hprime hbal
    rw [if_neg hr3, if_neg hout] at h
    have hcard : 0 < (T.filter (fun z => r ∣ z+1)).card :=
      Finset.card_pos.mpr ⟨p, mem_filter.mpr ⟨hp,hd⟩⟩
    have hs := supplier_count hr T
    omega
  have hunique (r : ℕ) (hr : r ∈ T) (p : ℕ) (hp : p ∈ T) (u : ℕ) (hu : u ∈ T)
      (hpdiv : r ∣ p+1) (hudiv : r ∣ u+1) : p = u := by
    obtain ⟨hrP,hr2,hr3,_⟩ := hT r hr
    have h := balance_valuation hN Nat.prime_three hr2 hprime hbal
    rw [if_neg hr3, if_pos hr] at h
    exact Finset.card_le_one.mp ((supplier_count hrP T).trans (by omega))
      p (mem_filter.mpr ⟨hp,hpdiv⟩) u (mem_filter.mpr ⟨hu,hudiv⟩)
  have hcount : (T.filter (fun p => 3 ∣ p+1)).card ≤ 2 := by
    have h := balance_valuation hN Nat.prime_three (by decide : 3 ≠ 2) hprime hbal
    rw [if_pos rfl, if_neg h3T] at h
    have hseed := Nat.prime_three.factorization_pos_of_dvd hN (three_dvd_odd_seed hodd)
    exact (supplier_count Nat.prime_three T).trans (by omega)
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  let L := T.filter (fun p => g p ∉ T)
  have hchain : (∏ p ∈ T, (1 + 1/(p:ℚ))) ≤ ∏ p ∈ L, beta p := by
    apply path_bound g beta T.card T rfl (fun p hp => (hprime p hp).pos)
    · intro p hp hc
      have h := two_mul_le (hprime _ hc) (hT _ hc).2.1 (hprime p hp) (hT p hp).2.1 (hg p).1
      have := (hprime _ hc).two_le
      omega
    · intro p hp u hu hc he
      exact hunique _ hc p hp u hu (hg p).1 (he ▸ (hg u).1)
    · exact fun p hp => beta_self (hprime p hp) (hT p hp).2.1
    · exact fun p hp hc => beta_step (hprime _ hc) (hT _ hc).2.1 (hprime p hp)
        (hT p hp).2.1 (hg p).1
  let C := L.filter (fun p => 3 ∣ p+1)
  let B := L.filter (fun p => ¬ 3 ∣ p+1)
  have hCsub : C ⊆ T.filter (fun p => 3 ∣ p+1) := by
    intro p hp
    obtain ⟨hL,h3⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hL).1,h3⟩
  have hC : (∏ p ∈ C, beta p) ≤ (4/3 : ℚ)*(8/7) := by
    apply three_terminal_product C ((card_le_card hCsub).trans hcount)
    intro p hp
    obtain ⟨hpT,h3⟩ := mem_filter.mp (hCsub hp)
    exact ⟨hprime p hpT,(hT p hpT).2.1,h3⟩
  have hB : (∏ p ∈ B, beta p) ≤ (32/30 : ℚ)*(128/124) := by
    apply mersenne_terminal_product
    intro p hp
    obtain ⟨hpL,h3⟩ := mem_filter.mp hp
    obtain ⟨hpT,hgp⟩ := mem_filter.mp hpL
    have hg1 : g p = 1 := by
      by_contra hn
      obtain ⟨hr,hr2,hr3⟩ := (hg p).2.2.1 hn
      exact hgp (hclosed p hpT _ hr hr2 (by simpa using hr3) (hg p).1)
    refine ⟨hprime p hpT,(hT p hpT).2.2.1,(hT p hpT).2.2.2,two_pow_of_no_odd_prime ?_⟩
    intro r hr hr2 hd
    have he : r = 3 := by simpa using (hg p).2.1 hg1 r hr hr2 hd
    exact h3 (he ▸ hd)
  have hB0 : 0 ≤ ∏ p ∈ B, beta p := by
    apply prod_nonneg
    intro p hp
    have hpT : p ∈ T := (mem_filter.mp (mem_filter.mp hp).1).1
    exact (by positivity : 0 ≤ 1+1/(p:ℚ)).trans (beta_self (hprime p hpT) (hT p hpT).2.1)
  apply hchain.trans
  rw [← prod_filter_mul_prod_filter_not L (fun p => 3 ∣ p+1) beta]
  calc
    _ ≤ ((4/3 : ℚ)*(8/7))*((32/30)*(128/124)) := mul_le_mul hC hB hB0 (by norm_num)
    _ = _ := by norm_num

end E1052Fourth
