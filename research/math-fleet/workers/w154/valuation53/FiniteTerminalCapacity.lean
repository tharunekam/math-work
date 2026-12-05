import Mathlib

/-! A finite capacity inequality for an injective choice of successors. The
vertices with no chosen successor bound the total weight by telescoping an
integer-valued potential. -/
namespace FiniteTerminalCapacity

open scoped BigOperators

/-- Cancel the potential on the successor image. Its complement has the same
cardinality as the set of terminals. -/
theorem telescope {α : Type*} [DecidableEq α] (S T : Finset α) (sub : T ⊆ S)
    (next : α → α) (weight potential : α → ℕ) (K : ℕ)
    (inside : ∀ p ∈ S \ T, next p ∈ S)
    (injective : Set.InjOn next (↑(S \ T) : Set α))
    (edge : ∀ p ∈ S \ T, weight p + potential (next p) ≤ potential p)
    (cap : ∀ p ∈ S, potential p ≤ K) :
    ∑ p ∈ S, weight p ≤ ∑ t ∈ T, (K - potential t + weight t) := by
  let U := S \ T
  let I := U.image next
  have image_sub : I ⊆ S := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact inside p hp
  have cardImage : I.card = U.card := Finset.card_image_of_injOn injective
  have count : (S \ I).card = T.card := by
    rw [Finset.card_sdiff_of_subset image_sub, cardImage]
    change S.card - (S \ T).card = T.card
    rw [Finset.card_sdiff_of_subset sub]
    have := Finset.card_le_card sub
    omega
  have imageSum : ∑ r ∈ I, potential r = ∑ p ∈ U, potential (next p) :=
    Finset.sum_image injective
  have descent := Finset.sum_le_sum edge
  change ∑ p ∈ U, (weight p + potential (next p)) ≤ ∑ p ∈ U, potential p at descent
  rw [Finset.sum_add_distrib, ← imageSum] at descent
  have lost : ∑ p ∈ S \ I, potential p ≤ T.card*K := by
    calc ∑ p ∈ S \ I, potential p ≤ ∑ _p ∈ S \ I, K :=
      Finset.sum_le_sum fun p hp => cap p (Finset.mem_sdiff.mp hp).1
      _ = T.card*K := by simp [count, nsmul_eq_mul]
  have wp : (∑ p ∈ U, weight p) + ∑ p ∈ T, weight p = ∑ p ∈ S, weight p :=
    Finset.sum_sdiff sub
  have pot : (∑ p ∈ U, potential p) + ∑ p ∈ T, potential p = ∑ p ∈ S, potential p :=
    Finset.sum_sdiff sub
  have cancel : (∑ p ∈ S \ I, potential p) + ∑ p ∈ I, potential p = ∑ p ∈ S, potential p :=
    Finset.sum_sdiff image_sub
  have cost : (∑ t ∈ T, (K - potential t + weight t)) + ∑ t ∈ T, potential t =
      T.card*K + ∑ t ∈ T, weight t := by
    rw [← Finset.sum_add_distrib]
    calc ∑ t ∈ T, (K - potential t + weight t + potential t) = ∑ t ∈ T, (K + weight t) := by
           apply Finset.sum_congr rfl
           intro t ht
           have bound := cap t (sub ht)
           omega
         _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
  omega

/-- A multiplicative drop supplies an additive drop for the floor logarithm. -/
theorem log_edge {b p r w : ℕ} (hb : 1 < b) (step : b^w*(r+1) ≤ p+1) :
    w + Nat.log b (r+1) ≤ Nat.log b (p+1) := by
  apply Nat.le_log_of_pow_le hb
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self b (Nat.succ_ne_zero r))).trans step

end FiniteTerminalCapacity
