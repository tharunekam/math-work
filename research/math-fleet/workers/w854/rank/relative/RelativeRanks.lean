import SegmentRanks

/-!
# Rank differences between independent sieve intervals

The segmented sieve and bit-count formula are due to @tushargupta-hy.
An arbitrary starting survivor count lets each interval certify its own
changes in strict prime rank independently of preceding intervals.
-/

namespace ForwardRanks854.Relative
open ForwardRanks854 H2Masks H2SegT

theorem verify_offset {A S k Y base : ℕ} {PL : List ℕ}
    (primes : PrimeList (k-1) PL) (cut : 3 ≤ k)
    (valid : k = Y ∨ (k ≤ Y ∧ Y ≤ 2*A+1 ∧ 2*(A+S) < k^2))
    (cap : S ≤ 524286) {o c : ℕ} (rows : List (ℕ × ℕ))
    (start : Fc Y (A+o) = base+c)
    (ok : verify (segTab A S PL) S o c rows = true) :
    ∀ p ∈ rows, Fc Y (A+p.1) = base+p.2 := by
  induction rows generalizing o c with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨t, d⟩
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hot, ht, hc⟩, tail⟩ := ok
    have now : Fc Y (A+t) = base+d := by
      rw [step primes cut valid cap hot ht, start, Nat.add_assoc, hc]
    intro q hq
    rcases List.mem_cons.mp hq with hq | hq
    · subst q
      exact now
    · exact ih now tail q hq

theorem prime_increment {a n Y d p : ℕ} (cut : 3 ≤ Y) (pa : Y ≤ a) (pn : Y ≤ n)
    (sa : a-1 < Y^2) (sn : n-1 < Y^2) (hp : Nat.primeCounting (Y-1) = p)
    (positive : 1 ≤ p) (counts : Fc Y (n/2) = Fc Y (a/2) + d) :
    Nat.primeCounting' n = Nat.primeCounting' a + d := by
  have beginRank := prime_equation (arg := a) (by omega) cut sa pa rfl hp
  have endRank := prime_equation (arg := n) (by omega) cut sn pn counts hp
  omega

end ForwardRanks854.Relative

#print axioms ForwardRanks854.Relative.verify_offset
#print axioms ForwardRanks854.Relative.prime_increment
