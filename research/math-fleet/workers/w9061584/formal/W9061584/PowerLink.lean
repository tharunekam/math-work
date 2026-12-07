import W9061584.FloorSound
import W9061584.MultiSound

namespace W9061584.Search

open W9061584.Sorted
open ArithmeticFunction

theorem power_extension_bounds {n a p k b : ℕ} {ps : List ℕ}
    (h : Rest n a (p::ps)) (P : Problem n) (hn : ps ≠ [])
    (hk : k ≤ n.factorization p) (hb : ∀ q ∈ ps, b ≤ q) :
    a*p^k < limit ∧ sigma 1 a * powSum p k < 2*(a*p^k) ∧
      a*p^k*b^ps.length < limit := by
  have hp := h.prime p (by simp)
  have hs := h.push
  have hlt := hs.m_lt P hn
  have hd : a*p^k ∣ a*p^(n.factorization p) :=
    Nat.mul_dvd_mul_left _ (pow_dvd_pow p hk)
  have hdiv := dvd_trans hd hs.m_dvd
  have hle : a*p^k ≤ a*p^(n.factorization p) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hk)
  have hpref := hle.trans_lt hlt
  have hdef := sigma_deficient P.primitive hdiv hpref
  rw [h.sigma_mul_head k] at hdef
  have htail := tailFactors_of_list ps hs.sorted hs.prime hs.odd hb hs.exp
  have hfloor := htail.bounds.1
  have ht : a*p^k*b^ps.length ≤ n := by
    rw [hs.eq_mul]
    exact Nat.mul_le_mul hle hfloor
  exact ⟨hpref.trans P.size,hdef,lt_of_le_of_lt ht P.size⟩

end W9061584.Search
