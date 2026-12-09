import Repeated41TailTwoPrimitivePrimesD20
import Repeated41TailMixedOrdinaryScanD20

namespace Repeated41TailTrillionPrimesD20

open Repeated41TailMixedCofactorsD20 Repeated41Tail1913Structure Repeated41TailRows
open Repeated41TailMixedRootOrderD20 Repeated41TailTwoPrimitivePrimesD20

set_option exponentiation.threshold 7100000
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

/-- Under the supplier laws, every ordinary primitive root belongs to this narrower progression. -/
theorem mixed_ordinary_progression {ordinary : ℕ → Prop} {u p n : ℕ} (laws : Laws u ordinary)
    (ho : ordinary p) (hp : PrimitivePrime p n) : 84779556 ∣ p - 1 := by
  obtain ⟨prime, _, _, _, _, step, large⟩ := hp
  have hsucc := (Repeated41TailOrdinaryOrderD20.excludes_anchor_successors laws (by omega : 15 < p) ho).1
  have hn : ¬ 3 ∣ p := by
    intro div
    rcases (Nat.dvd_prime prime).mp div with one | eq <;> omega
  have three : 3 ∣ p - 1 := by omega
  exact (by decide : Nat.Coprime 3 (4 * index)).mul_dvd_of_dvd_of_dvd three step

/-- The 12,000 certified remainders put every ordinary primitive root above one trillion. -/
theorem primitive_trillion_bound {ordinary : ℕ → Prop} {u p n : ℕ} (laws : Laws u ordinary)
    (ho : ordinary p) (hp : PrimitivePrime p n) : 1017439451557 ≤ p := by
  obtain ⟨k, hk⟩ := mixed_ordinary_progression laws ho hp
  obtain ⟨_, _, factor, _, _, _, older⟩ := hp
  have eq : p = 84779556 * k + 1 := by omega
  have positive : 1 ≤ k := by omega
  have beyond : 12001 ≤ k := by
    by_contra! small
    apply Repeated41TailMixedOrdinaryScanD20.no_small_step positive (by omega)
    rw [show 12 * (2657 * 2659) * k + 1 = p from eq.symm]
    exact factor
  omega

/-- Every member of the ten-prime support subset lies above three billion; it contains
two distinct primitive quotient primes that each lie beyond one trillion. -/
theorem ten_with_two_trillion {ordinary : ℕ → Prop} {u : ℕ} (laws : Laws u ordinary)
    (h57 : 2657 ∣ u) (h59 : 2659 ∣ u) :
    ∃ (S : Finset ℕ) (p q : ℕ), 10 ≤ S.card ∧ p ∈ S ∧ q ∈ S ∧ p ≠ q ∧
      (∀ r ∈ S, r.Prime ∧ r ∉ anchors ∧ ordinary r ∧ r ∣ 4 ^ index + 1 ∧ 3188431885 ≤ r) ∧
      PrimitivePrime p newLeft ∧ PrimitivePrime q newRight ∧
      84779556 ∣ p - 1 ∧ 84779556 ∣ q - 1 ∧ 1017439451557 ≤ p ∧ 1017439451557 ≤ q := by
  obtain ⟨A, large, members⟩ := ten_large laws h57 h59
  obtain ⟨p, q, diff, op, oq, pp, pq⟩ := two_large_primitive laws h57 h59
  have data {r n : ℕ} (hr : ordinary r) (primitive : PrimitivePrime r n) :
      r.Prime ∧ r ∉ anchors ∧ ordinary r ∧ r ∣ 4 ^ index + 1 ∧ 3188431885 ≤ r := by
    obtain ⟨prime, _, factor, _, _, _, lower⟩ := primitive
    have outside : r ∉ anchors := by
      intro mem
      have check : anchors.all (fun x => decide (x ≤ 8191)) = true := by decide
      have bound : r ≤ 8191 := of_decide_eq_true (List.all_eq_true.mp check r mem)
      omega
    exact ⟨prime, outside, hr, factor, by omega⟩
  refine ⟨insert p (insert q A), p, q, ?_, by simp, by simp, diff, ?_, pp, pq,
    mixed_ordinary_progression laws op pp, mixed_ordinary_progression laws oq pq,
    primitive_trillion_bound laws op pp, primitive_trillion_bound laws oq pq⟩
  · exact large.trans (Finset.card_le_card (fun r hr => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr)))
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | rest
    · exact data op pp
    rcases Finset.mem_insert.mp rest with rfl | ar
    · exact data oq pq
    · exact members r ar

/-- These two ordinary primes are outside every catalogue bounded by one trillion. -/
theorem two_outside_trillion_catalogue {ordinary : ℕ → Prop} {u : ℕ} (laws : Laws u ordinary)
    (h57 : 2657 ∣ u) (h59 : 2659 ∣ u) (C : Finset ℕ) (cap : ∀ r ∈ C, r ≤ 1000000000000) :
    ∃ p q : ℕ, p ≠ q ∧ p ∉ C ∧ q ∉ C ∧ ordinary p ∧ ordinary q ∧
      PrimitivePrime p newLeft ∧ PrimitivePrime q newRight := by
  obtain ⟨p, q, diff, op, oq, pp, pq⟩ := two_large_primitive laws h57 h59
  have lp := primitive_trillion_bound laws op pp
  have lq := primitive_trillion_bound laws oq pq
  refine ⟨p, q, diff, ?_, ?_, op, oq, pp, pq⟩
  · intro mem
    have := cap p mem
    omega
  · intro mem
    have := cap q mem
    omega

/-- If the whole ordinary support is bounded by one trillion, the two residual indices cannot coexist. -/
theorem no_coexistence_under_trillion_cap {ordinary : ℕ → Prop} {u : ℕ} (laws : Laws u ordinary)
    (cap : ∀ p, ordinary p → p ≤ 1000000000000) : ¬(2657 ∣ u ∧ 2659 ∣ u) := by
  rintro ⟨h57, h59⟩
  obtain ⟨p, _, _, op, _, pp, _⟩ := two_large_primitive laws h57 h59
  have lower := primitive_trillion_bound laws op pp
  have upper := cap p op
  omega

#print axioms no_coexistence_under_trillion_cap
#print axioms mixed_ordinary_progression
#print axioms primitive_trillion_bound
#print axioms ten_with_two_trillion
#print axioms two_outside_trillion_catalogue
end Repeated41TailTrillionPrimesD20
