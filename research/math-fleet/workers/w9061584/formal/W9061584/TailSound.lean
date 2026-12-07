import W9061584.Evaluator
import Cofactor

namespace W9061584.Search

def geomTail (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | e+1 => geomTail p e + p^e

theorem peel_sound {p c : ℕ} (hp : 0 < p) (hc : c % p ≠ 0) :
    ∀ (f e s r t : ℕ), peel p f (p^e*c) s = some (r,t) →
      r=c ∧ t=s*p^e + geomTail p e := by
  intro f
  induction f with
  | zero => simp [peel]
  | succ f ih =>
    intro e s r t h
    cases e with
    | zero =>
      simp [peel,hc] at h
      simp [geomTail, ← h.1, ← h.2]
    | succ e =>
      have he : p^(e+1)*c = p*(p^e*c) := by rw [pow_succ']; ac_rfl
      have hdiv : p*(p^e*c)/p = p^e*c := Nat.mul_div_cancel_left _ hp
      simp only [peel, he, Nat.mul_mod_right, if_true, hdiv] at h
      obtain ⟨hr,ht⟩ := ih e (s*p+1) r t h
      refine ⟨hr, ?_⟩
      rw [ht, geomTail, pow_succ]
      ring

theorem squarefreePair_possible {lo p q : ℕ} (hl : lo ≤ p) (hpq : p ≤ q) :
    squarefreePairPossible (p*q) ((p+1)*(q+1)) lo = true := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hpq
  have hz : (p+1)*(p+k+1) = p*(p+k) + (p+(p+k)) + 1 := by ring
  have hb : (p+1)*(p+k+1) - p*(p+k) - 1 = p+(p+k) := by rw [hz]; omega
  have hdisc : (p+(p+k))*(p+(p+k)) = 4*(p*(p+k)) + k^2 := by ring
  unfold squarefreePairPossible
  simp only [hb,hdisc]
  have hnot : ¬(4*(p*(p+k)) + k^2 < 4*(p*(p+k))) := by omega
  have hs : Nat.sqrt (k^2) = k := Nat.sqrt_eq' k
  simp only [hnot, if_false, Nat.add_sub_cancel_left, hs]
  have hk : k*k = k^2 := by ring
  simp [hk,show p + (p+k) - k = 2*p by omega,hl]
end W9061584.Search
