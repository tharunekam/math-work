import RankPrefixStabilization

namespace RankPrefixObstruction

open RankPrefixStabilization
open scoped BigOperators

/-- With a fixed cap coefficient, if there is any infinite ruler, one of its
length-m prefixes admits no componentwise strict improvement at any sufficiently
deep finite horizon. Later marks of the competitor are completely free. -/
theorem exists_uniformly_minimal_prefix (D m : ℕ)
    (existsRuler : ∃ a, InfiniteRuler D a) :
    ∃ a, InfiniteRuler D a ∧ ∃ H₀ ≥ m, ∀ H ≥ H₀, ∀ b : ℕ → ℕ,
      FiniteRuler D H b → (∀ i : Fin m, b i.val ≤ a i.val) →
      ∀ i : Fin m, b i.val = a i.val := by
  classical
  let weight (a : ℕ → ℕ) := ∑ i : Fin m, a i.val
  let P (n : ℕ) := ∃ a, InfiniteRuler D a ∧ weight a = n
  have hex : ∃ n, P n := by
    obtain ⟨a, ha⟩ := existsRuler
    exact ⟨_, a, ha, rfl⟩
  obtain ⟨a, ha, hw⟩ := Nat.find_spec hex
  obtain ⟨H₀, hm, hc⟩ := projected_sets_stabilize D m
  refine ⟨a, ha, H₀, hm, ?_⟩
  intro H hH b hb hle i
  have hext : FiniteExtension D H (fun j : Fin m => b j.val) :=
    ⟨b, hb, fun _ => rfl⟩
  obtain ⟨c, hci, hagree⟩ := (hc H hH _).mp hext
  have hmin := Nat.find_min' hex (show P (weight c) from ⟨c, hci, rfl⟩)
  rw [← hw] at hmin
  by_contra hn
  have hlt : b i.val < a i.val := lt_of_le_of_ne (hle i) hn
  have hsum : weight c < weight a := by
    apply Finset.sum_lt_sum
    · intro j _
      exact (hagree j).le.trans (hle j)
    · exact ⟨i, Finset.mem_univ _, (hagree i).trans_lt hlt⟩
  exact (not_lt_of_ge hmin) hsum

/-- Every order-preserving, cap-preserving attempt to improve a minimal
early prefix has two distinct unordered index pairs with equal sums. -/
theorem exists_finite_collision_barrier (D m : ℕ)
    (existsRuler : ∃ a, InfiniteRuler D a) :
    ∃ a, InfiniteRuler D a ∧ ∃ H₀ ≥ m, ∀ H ≥ H₀, ∀ b : ℕ → ℕ,
      (∀ i j, i < j → j ≤ 2^H → b i < b j) →
      (∀ k, k ≤ H → b (2^k) ≤ cap D k) →
      (∀ i : Fin m, b i.val ≤ a i.val) → (∃ i : Fin m, b i.val < a i.val) →
      ∃ i j u v, i ≤ 2^H ∧ j ≤ 2^H ∧ u ≤ 2^H ∧ v ≤ 2^H ∧
        b i + b j = b u + b v ∧ ¬ ((i=u ∧ j=v) ∨ (i=v ∧ j=u)) := by
  classical
  obtain ⟨a,ha,H₀,hm,hbar⟩ := exists_uniformly_minimal_prefix D m existsRuler
  refine ⟨a,ha,H₀,hm,?_⟩
  intro H hH b hinc hcap hle hlt
  by_contra hn
  have hsid : ∀ i j u v, i ≤ 2^H → j ≤ 2^H → u ≤ 2^H → v ≤ 2^H →
      b i+b j=b u+b v → ((i=u ∧ j=v) ∨ (i=v ∧ j=u)) := by
    intro i j u v hi hj hu hv hs
    by_contra hne
    exact hn ⟨i,j,u,v,hi,hj,hu,hv,hs,hne⟩
  obtain ⟨i,hi⟩ := hlt
  exact hi.ne (hbar H hH b ⟨hinc,hsid,hcap⟩ hle i)

end RankPrefixObstruction
