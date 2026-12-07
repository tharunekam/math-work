import W9061584.CaseBridge
import W9061584.Witness
import W9061584.CRTSound
import W9061584.LowProductSound

namespace W9061584.Search

open W9061584.Sorted
open ArithmeticFunction
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def EveryBranch : Prop :=
  ∀ {n a i p : ℕ} {ps : List ℕ} (cont : ℕ → ℕ → ℕ → Bool),
    Problem n → Rest n a (p::ps) → ps ≠ [] →
    (∀ k < i, ∀ q ∈ p::ps, primeAt k < q) →
    primeScan cont a (sigma 1 a) ps.length primes.size i = true →
    ∃ j, (∀ k < j, ∀ q ∈ ps, primeAt k < q) ∧
      cont (a*p^(n.factorization p)) (sigma 1 (a*p^(n.factorization p))) j = true

theorem verify_sound (table : ∀ p, p.Prime → PrimeBarrier p) (branch : EveryBranch)
    {n δ a i : ℕ} {ps ds : List ℕ} (P : Problem n)
    (hδ : sigma 1 n = 2*n+δ) (global : δ ∈ goals) (large : 62 < n) (hd27 : 27 ∣ n)
    (h : Rest n a ps) (before : ∀ k < i, ∀ q ∈ ps, primeAt k < q) (mem : δ ∈ ds)
    (accept : verify ps.length a (sigma 1 a) i ds = true) : n.Pseudoperfect := by
  induction ps generalizing a i ds with
  | nil => simp [verify] at accept
  | cons p ps ih =>
    have hdef := h.deficient P (by simp)
    have hlt := (h.m_lt P (by simp)).trans P.size
    have hguard : ¬(limit ≤ a ∨ 2*a ≤ sigma 1 a) := by
      change a < limit at hlt
      omega
    rw [List.length_cons,verify,if_neg hguard] at accept
    let g := Nat.gcd (sigma 1 a) (2*a)
    let ds' := ds.filter (fun e => e%g==0 && !covered a e)
    have hdg : g ∣ δ := h.gcd_dvd hδ
    by_cases hcov : covered a δ = true
    · obtain ⟨D,hD,hw⟩ := covered_subset global large hd27 h.m_dvd hcov
      apply pseudo_of_subset P hD
      omega
    have hmem : δ ∈ ds' := by simp [ds',mem,Nat.mod_eq_zero_of_dvd hdg,hcov]
    have hnempty : ds'.isEmpty = false := by
      cases hds : ds' with
      | nil => simp [hds] at hmem
      | cons => rfl
    change (if ds'.isEmpty then true else _) = true at accept
    rw [hnempty] at accept
    simp only [Bool.false_eq_true,if_false] at accept
    split at accept
    · have hlow (q : ℕ) (hq : q ∈ p::ps) : primeAt i ≤ q := by
        have hp := h.prime q hq
        by_cases hi : 2 ≤ primeAt i
        · exact (table q hp i (fun j hj => ne_of_lt (before j hj q hq)) hi).2
        · have := hp.two_le; omega
      have tail := tailFactors_of_list (p::ps) h.sorted h.prime h.odd hlow h.exp
      obtain ⟨hs,hr,ht,hsig,hdiv⟩ := cofactor_quantities P h hδ
      have htail := tailReject_sound table tail
      rw [←hdiv] at htail
      have hc := crtCheck_hit ds' hmem hs (rfl : g = Nat.gcd (sigma 1 a) (2*a))
        hdg hr ht hsig (TailFactors.residualOK tail) htail
      simp only [List.length_cons] at hc
      rw [hc] at accept
      contradiction
    · split at accept
      · contradiction
      rename_i hn
      have hn' : ps ≠ [] := by intro e; subst ps; simp at hn
      obtain ⟨j,hj,hnext⟩ := branch _ P h hn' before accept
      exact ih h.push hj hmem hnext

end W9061584.Search
