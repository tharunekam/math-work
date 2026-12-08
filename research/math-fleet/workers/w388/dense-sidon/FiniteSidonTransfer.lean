import FormalConjecturesForMathlib.Combinatorics.Basic
import SidonPrefixCompactness

namespace DenseSidon

/-- Uniformity at earlier cutoffs is sufficient, even when the approximating
Sidon sets have no inclusion relations. -/
theorem exists_dense_sidon_of_finite_windows (C T : ℕ → ℕ)
    (finite : ∀ m : ℕ, ∃ S : Set ℕ, IsSidon S ∧
      ∀ k N : ℕ, 2 < k → k ≤ m → T k ≤ N → N ≤ m →
        N ^ (k-2) ≤ C k ^ (2*k) * ((Set.Icc 1 N) ∩ S).ncard ^ (2*k)) :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      ∀ k : ℕ, 2 < k → ∃ c n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N →
        N ^ (k-2) ≤ c ^ (2*k) * ((Set.Icc 1 N) ∩ A).ncard ^ (2*k) := by
  classical
  let sets := fun m => Classical.choose (finite m)
  let f := fun m t => decide (t ∈ sets m)
  obtain ⟨pattern, agree⟩ := cofinal_prefix_limit f
  let A : Set ℕ := {t | pattern t = true}
  have same (m t : ℕ) (h : f m t = pattern t) : t ∈ sets m ↔ t ∈ A := by
    change t ∈ sets m ↔ pattern t = true
    rw [← h]
    exact decide_eq_true_eq.symm
  have hs : IsSidon A := by
    intro a ha b hb c hc d hd eq
    let W := a+b+c+d+1
    obtain ⟨m, _, hm⟩ := agree W 0
    exact (Classical.choose_spec (finite m)).1 _ ((same m a (hm a (by dsimp [W]; omega))).2 ha)
      _ ((same m b (hm b (by dsimp [W]; omega))).2 hb)
      _ ((same m c (hm c (by dsimp [W]; omega))).2 hc)
      _ ((same m d (hm d (by dsimp [W]; omega))).2 hd) eq
  have bounds (k N : ℕ) (hk : 2 < k) (hn : T k ≤ N) :
      N ^ (k-2) ≤ C k ^ (2*k) * ((Set.Icc 1 N) ∩ A).ncard ^ (2*k) := by
    obtain ⟨m, hm, ha⟩ := agree (N+1) (max k N)
    have eqs : (Set.Icc 1 N) ∩ sets m = (Set.Icc 1 N) ∩ A := by
      ext t
      constructor
      · rintro ⟨hi, h⟩
        exact ⟨hi, (same m t (ha t (by have := hi.2; omega))).1 h⟩
      · rintro ⟨hi, h⟩
        exact ⟨hi, (same m t (ha t (by have := hi.2; omega))).2 h⟩
    simpa only [eqs] using (Classical.choose_spec (finite m)).2 k N hk
      ((le_max_left k N).trans hm) hn ((le_max_right k N).trans hm)
  refine ⟨A, ?_, hs, fun k hk => ⟨C k, T k, fun N hn => bounds k N hk hn⟩⟩
  intro hfin
  let K := C 3 ^ 6 * A.ncard ^ 6
  let N := max (T 3) (K+1)
  have hK : K+1 ≤ N := le_max_right _ _
  have hb := bounds 3 N (by decide) (show T 3 ≤ N from le_max_left _ _)
  have hcard : ((Set.Icc 1 N) ∩ A).ncard ≤ A.ncard :=
    Set.ncard_le_ncard Set.inter_subset_right hfin
  have hc : C 3 ^ 6 * ((Set.Icc 1 N) ∩ A).ncard ^ 6 ≤ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard 6)
  have hn : N ≤ C 3 ^ 6 * ((Set.Icc 1 N) ∩ A).ncard ^ 6 := by simpa using hb
  omega

#print axioms exists_dense_sidon_of_finite_windows

end DenseSidon
