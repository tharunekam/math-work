import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Nat.Prime.Basic

namespace W388ProtectedGaps

/-- Enough permissible rows at each site and enough permissible sites at each row
give a simultaneous choice of distinct rows. -/
theorem match_of_degree_bounds {I P : Type*} [Fintype I] [Fintype P] [DecidableEq P]
    (allowed : I → Finset P) (threshold : Nat)
    (room : Fintype.card I ≤ Fintype.card P)
    (left : ∀ x, threshold ≤ (allowed x).card)
    (right : ∀ p, (Finset.univ.filter (fun x : I => p ∉ allowed x)).card ≤ threshold) :
    ∃ f : I → P, Function.Injective f ∧ ∀ x, f x ∈ allowed x := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' allowed).mp
  intro s
  by_cases empty : s = ∅
  · simp [empty]
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  by_cases small : s.card ≤ threshold
  · apply small.trans ((left x).trans (Finset.card_le_card ?_))
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨x, hx, hp⟩
  have full : s.biUnion allowed = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro p
    by_contra absent
    have incl : s ⊆ Finset.univ.filter (fun x : I => p ∉ allowed x) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hit =>
        absent (Finset.mem_biUnion.mpr ⟨y, hy, hit⟩)⟩
    exact small ((Finset.card_le_card incl).trans (right p))
  rw [full, Finset.card_univ]
  exact (Finset.card_le_univ s).trans room

/-- A positive integer below q² has at most one distinct prime divisor at least q. -/
theorem at_most_one_large_divisor (rows : Finset Nat) {q n : Nat}
    (positive : 0 < n) (short : n < q*q) (large : ∀ p ∈ rows, Nat.Prime p ∧ q ≤ p) :
    (rows.filter (fun p => p ∣ n)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp r hr
  obtain ⟨hp, pd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hr, rd⟩ := Finset.mem_filter.mp hr
  obtain ⟨pprime, pq⟩ := large p hp
  obtain ⟨rprime, rq⟩ := large r hr
  by_contra distinct
  have product : p*r ∣ n :=
    ((Nat.coprime_primes pprime rprime).mpr distinct).mul_dvd_of_dvd_of_dvd pd rd
  exact (Nat.not_le_of_lt short) ((Nat.mul_le_mul pq rq).trans (Nat.le_of_dvd positive product))

/-- Protecting both endpoints costs at most two of the large prime labels for this site. -/
theorem at_most_two_forbidden (rows : Finset Nat) {q left right : Nat}
    (hl : 0 < left) (hr : 0 < right) (sl : left < q*q) (sr : right < q*q)
    (large : ∀ p ∈ rows, Nat.Prime p ∧ q ≤ p) :
    (rows.filter (fun p => p ∣ left ∨ p ∣ right)).card ≤ 2 := by
  let A := rows.filter (fun p => p ∣ left)
  let B := rows.filter (fun p => p ∣ right)
  have ha : A.card ≤ 1 := at_most_one_large_divisor rows hl sl large
  have hb : B.card ≤ 1 := at_most_one_large_divisor rows hr sr large
  have sub : rows.filter (fun p => p ∣ left ∨ p ∣ right) ⊆ A ∪ B := by
    intro p hp
    obtain ⟨member, dl | dr⟩ := Finset.mem_filter.mp hp
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨member, dl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨member, dr⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le A B).trans (by omega))

#print axioms match_of_degree_bounds
#print axioms at_most_one_large_divisor
#print axioms at_most_two_forbidden

end W388ProtectedGaps
