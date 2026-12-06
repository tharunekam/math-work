import FormalConjecturesForMathlib.Combinatorics.Basic

namespace Erdos39

/-- Positive differences from the two sets never coincide. -/
def DisjointPositiveDifferences (B C : Set ℕ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, a < b →
    ∀ u ∈ C, ∀ v ∈ C, u < v → b - a ≠ v - u

private theorem mixed_sum_unique {B C : Set ℕ}
    (hd : DisjointPositiveDifferences B C) {a b u v : ℕ}
    (ha : a ∈ B) (hb : b ∈ B) (hu : u ∈ C) (hv : v ∈ C)
    (he : a + u = b + v) : a = b ∧ u = v := by
  by_cases hab : a = b
  · exact ⟨hab, by omega⟩
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact False.elim ((hd a ha b hb hlt v hv u hu (by omega)) (by omega))
    · exact False.elim ((hd b hb a ha hgt u hu v hv (by omega)) (by omega))

/-- Separated Sidon blocks with disjoint positive differences have a Sidon union.
The upper bounds imply that sums containing zero, one, or two translated terms
lie in disjoint intervals. -/
theorem isSidon_separated_union (B C : Set ℕ) (M N L : ℕ)
    (hB : IsSidon B) (hC : IsSidon C)
    (hM : ∀ b ∈ B, b ≤ M) (hN : ∀ c ∈ C, c ≤ N)
    (hL : 2 * M < L) (hL' : M + N < L)
    (hd : DisjointPositiveDifferences B C) :
    IsSidon (B ∪ (fun x : ℕ => L + x) '' C) := by
  have parts {x : ℕ} (hx : x ∈ B ∪ (fun t : ℕ => L + t) '' C) :
      (x ∈ B ∧ x ≤ M) ∨ ∃ t ∈ C, t ≤ N ∧ x = L + t := by
    rcases hx with hx | ⟨t, ht, he⟩
    · exact Or.inl ⟨hx, hM x hx⟩
    · exact Or.inr ⟨t, ht, hN t ht, he.symm⟩
  intro i hi j hj k hk l hl he
  rcases parts hi with ⟨hiB, hiM⟩ | ⟨u, huC, huN, rfl⟩ <;>
    rcases parts hj with ⟨hjB, hjM⟩ | ⟨v, hvC, hvN, rfl⟩ <;>
    rcases parts hk with ⟨hkB, hkM⟩ | ⟨w, hwC, hwN, rfl⟩ <;>
    rcases parts hl with ⟨hlB, hlM⟩ | ⟨z, hzC, hzN, rfl⟩
  · exact hB i hiB j hjB k hkB l hlB he
  · omega
  · omega
  · obtain ⟨hij, hwz⟩ := mixed_sum_unique hd hiB hjB hwC hzC (by omega)
    exact Or.inl ⟨hij, by omega⟩
  · omega
  · omega
  · obtain ⟨hil, hwv⟩ := mixed_sum_unique hd hiB hlB hwC hvC (by omega)
    exact Or.inr ⟨hil, by omega⟩
  · omega
  · omega
  · obtain ⟨hkj, huz⟩ := mixed_sum_unique hd hkB hjB huC hzC (by omega)
    exact Or.inr ⟨by omega, hkj⟩
  · omega
  · omega
  · obtain ⟨hkl, huv⟩ := mixed_sum_unique hd hkB hlB huC hvC (by omega)
    exact Or.inl ⟨by omega, hkl⟩
  · omega
  · omega
  · rcases hC u huC v hvC w hwC z hzC (by omega) with ⟨huv, hwz⟩ | ⟨huz, hwv⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

end Erdos39
