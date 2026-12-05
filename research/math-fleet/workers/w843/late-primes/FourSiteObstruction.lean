prelude
import Init.Data.List.Lemmas
import Init.Data.Nat.Div.Lemmas
import Init.Omega

/-! A sharp four-site obstruction to ignoring the color of each matched edge. -/

namespace Fleet687.Obstruction

def Covered (p q a b n : Nat) : Prop := n % p = a % p ∨ n % q = b % q

/-- When q = p+d and p does not divide d, the four sites 0,d,p,q admit
an uncolored perfect matching using two p-pairs. The q-pair meets both of
them. No two chosen residues cover all four sites. -/
theorem uncovered_in_four {p d : Nat} (hp : 0 < p) (hd : 0 < d) (rem : d % p ≠ 0) :
    ¬ ∃ a b : Nat, ∀ n ∈ [0, d, p, p+d], Covered p (p+d) a b n := by
  rintro ⟨a, b, all⟩
  have hdp : d < p+d := by omega
  have hpq : p < p+d := by omega
  have residue : (p+d) % p = d % p := by simp [Nat.add_mod]
  have h0 : 0 = a % p ∨ 0 = b % (p+d) := by
    simpa only [Covered, Nat.zero_mod] using all 0 (by simp)
  have h1 : d % p = a % p ∨ d = b % (p+d) := by
    simpa only [Covered, Nat.mod_eq_of_lt hdp] using all d (by simp)
  have h2 : 0 = a % p ∨ p = b % (p+d) := by
    simpa only [Covered, Nat.mod_self, Nat.mod_eq_of_lt hpq] using all p (by simp)
  have h3 : d % p = a % p ∨ 0 = b % (p+d) := by
    simpa only [Covered, Nat.mod_self, residue] using all (p+d) (by simp)
  omega

/-- Every one-site deletion has an explicit complete residue assignment. -/
theorem all_deletions_covered (p d : Nat) :
    (∀ n ∈ [d, p, p+d], Covered p (p+d) d p n) ∧
    (∀ n ∈ [0, p, p+d], Covered p (p+d) 0 0 n) ∧
    (∀ n ∈ [0, d, p+d], Covered p (p+d) d 0 n) ∧
    (∀ n ∈ [0, d, p], Covered p (p+d) 0 d n) := by
  have residue : (p+d) % p = d % p := by simp [Nat.add_mod]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro n hn <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn <;>
    rcases hn with rfl | rfl | rfl <;> simp [Covered, residue]

/-- Each color has a pair, while the two disjoint p-pairs cover all sites. -/
theorem individual_pairs (p d : Nat) :
    0 % p = p % p ∧ d % p = (p+d) % p ∧ 0 % (p+d) = (p+d) % (p+d) := by
  simp [Nat.add_mod]

#print axioms uncovered_in_four
#print axioms all_deletions_covered
#print axioms individual_pairs

end Fleet687.Obstruction
