import Endpoint
import DisjointTransversals

open Finset

namespace EFLTrades

/-- The zero-sum dependence in the registered nonuniform and uniform
high-rank packing cases forces strictly more than twice the minimum rank
many leaders. The ambient family and the uncovered lines can be nonuniform. -/
theorem strict_leader_bound {n r k : ℕ} (L : Fin k → Finset (Fin n))
    (U : Finset (Finset (Fin n))) (inj : Function.Injective L) (hr : 3 ≤ r)
    (hn : 2 * r * r - r ≤ n) (deficit : n < U.card + k) (hk : 2 * r ≤ k)
    (rank : ∀ i, r ≤ (L i).card)
    (linear : ∀ i j, i ≠ j → (L i ∩ L j).card ≤ 1)
    (ulin : ∀ C ∈ U, ∀ D ∈ U, C ≠ D → (C ∩ D).card ≤ 1)
    (hits : ∀ i, ∀ C ∈ U, (L i ∩ C).Nonempty)
    (g : Fin k → ℝ) (nz : ∃ i, g i ≠ 0) (total : (∑ i, g i) = 0)
    (cols : ∀ x : Fin n, (∑ i, g i * (if x ∈ L i then (1 : ℝ) else 0)) = 0) :
    2 * r < k := by
  classical
  by_contra! hle
  have keq : k = 2 * r := by omega
  let _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let K := univ.image L
  let w (B : Finset (Fin n)) := g (Function.invFun L B)
  have wL (i : Fin k) : w (L i) = g i := congrArg g (Function.leftInverse_invFun inj i)
  have sumK (f : Finset (Fin n) → ℝ) : (∑ B ∈ K, f B) = ∑ i, f (L i) :=
    sum_image (fun _ _ _ _ eqn => inj eqn)
  have image_mem (i : Fin k) : L i ∈ K := mem_image_of_mem L (mem_univ i)
  have sizeK : K.card = 2 * r := by
    simpa only [K, card_image_of_injective _ inj, card_univ, Fintype.card_fin] using keq
  have balance (x : Fin n) : ∑ B ∈ K.filter (x ∈ ·), w B = 0 := by
    rw [sum_filter, sumK]
    simpa only [wL, mul_ite, mul_one, mul_zero] using cols x
  have totalK : ∑ B ∈ K, w B = 0 := by
    rw [sumK]
    simpa only [wL] using total
  have nonzero : ∃ A ∈ K, w A ≠ 0 := by
    obtain ⟨i, hi⟩ := nz
    exact ⟨L i, image_mem i, by rwa [wL]⟩
  have rankK (A) (ha : A ∈ K) : r ≤ A.card := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact rank i
  have linearK (A) (ha : A ∈ K) (B) (hb : B ∈ K) (hne : A ≠ B) :
      (A ∩ B).card ≤ 1 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact linear i j (fun eqn => hne (congrArg L eqn))
  obtain ⟨A, hA, B, hB, _, ar, br, disj⟩ := two_disjoint_of_endpoint K w r hr
    rankK linearK totalK nonzero balance sizeK
  obtain ⟨i, _, rfl⟩ := mem_image.mp hA
  obtain ⟨j, _, rfl⟩ := mem_image.mp hB
  exact (Nat.not_lt_of_ge hle) (Erdos19Packing.more_than_twice_rank U (L i) (L j)
    disj ar br hr hn deficit ulin (hits i) (hits j))

end EFLTrades
