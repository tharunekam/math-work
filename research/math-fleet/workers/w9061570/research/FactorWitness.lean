import FormalConjectures.OEIS.«67599»

/-!
# Certified factor-list reconstruction for A067599

A sorted list of certified prime factors with the prescribed product and
encoding supplies a witness to the fixed-point existence statement.
-/

namespace OeisA67599Research

/-- Reconstruct the exact ascending list used by the upstream decimal encoding.
The permutation and sortedness argument follows the public R1.H2 proof by caa1982. -/
theorem factorList_from_certificate {n : ℕ} (ps : List ℕ)
    (product : ps.prod = n) (prime : ∀ p ∈ ps, Nat.Prime p)
    (ordered : ps.Pairwise (· ≤ ·)) : n.primeFactorsList = ps := by
  have perm : ps.Perm n.primeFactorsList := by
    apply Nat.primeFactorsList_unique
    · exact product
    · exact prime
  exact (List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂)
    ordered (Nat.primeFactorsList_sorted n).pairwise perm).symm

/-- An independently certified list permits a witness proof without asking the
kernel to factor the proposed (possibly large) natural number by trial division. -/
theorem exists_of_factor_certificate {n : ℕ} (hn : 2 ≤ n) (ps : List ℕ)
    (product : ps.prod = n) (prime : ∀ p ∈ ps, Nat.Prime p)
    (ordered : ps.Pairwise (· ≤ ·))
    (encoding : (ps.dedup.flatMap (fun p => [p, ps.count p])).foldl
      OeisA67599.concatenateNats 0 = n) :
    ∃ N : ℕ, 2 ≤ N ∧ OeisA67599.a N = N := by
  refine ⟨n, hn, ?_⟩
  unfold OeisA67599.a
  rw [if_neg (Nat.not_lt.mpr hn), factorList_from_certificate ps product prime ordered]
  exact encoding

end OeisA67599Research
