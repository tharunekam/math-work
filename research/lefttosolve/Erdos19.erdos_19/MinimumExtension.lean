import BlockedPalette
import MinimumMobileLines
import NeighborhoodCosts

open Finset

namespace Erdos19Packing

/-- A deletion coloring of a minimum line extends in this range, even when
the remaining lines have different cardinalities. -/
theorem extend_minimum_coloring {n t : ℕ} (K : Finset (Finset (Fin n)))
    (x : Finset (Fin n)) (c : Finset (Fin n) → Fin n) (hx : x ∈ K)
    (rankX : x.card = t) (ht : 2 ≤ t)
    (size : ∀ A ∈ K, t ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (old : ∀ A ∈ K, ∀ B ∈ K, A ≠ x → B ≠ x → A ≠ B → c A = c B → Disjoint A B)
    (cutoff : let M := (n - 1) / (t - 1) + (t - 1) * (t - 1)
              K.card + 2 * M + max M (t * t) ≤ 3 * n) :
    ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  by_contra bad
  obtain ⟨U, big, entry, hit⟩ := minimum_mobile_family K x c hx rankX ht size linear old bad
  have four : 2 * 2 ≤ t * t := Nat.mul_le_mul ht ht
  obtain ⟨y, uy, z, uz, ne⟩ := one_lt_card.mp (show 1 < U.card by omega)
  have ye := entry y uy
  have ze := entry z uz
  let H (a b : Finset (Fin n)) := (a ∩ b).Nonempty
  have hxAll (i : Fin n) : ∃ A ∈ K.erase x, c A = i ∧ H x A := by
    have handles := (mobile_family K x c hx old bad).1
    obtain ⟨A, hA, col⟩ := handles i
    exact ⟨A,(mem_filter.mp hA).1,col,(mem_filter.mp hA).2⟩
  have mobileAll (a) (ha : a ∈ U) (i : Fin n) : ∃ A ∈ K.erase x, c A = i ∧ H a A := by
    obtain ⟨A, hA, meet, ai⟩ := hit a ha i
    exact ⟨A,hA,ai,meet⟩
  have cost := three_color_witness_budget (K.erase x) c (H x) (H y) (H z)
    hxAll (mobileAll y uy) (mobileAll z uz)
  have restrict (a b : Finset (Fin n)) :
      ((K.erase x).filter (fun A => H a A ∧ H b A)).card ≤
        (K.filter (fun A => H a A ∧ H b A)).card := by
    apply card_le_card
    intro A hA
    exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩
  have yK := mem_erase.mp ye.1
  have zK := mem_erase.mp ze.1
  have xy := (restrict x y).trans <|
    intersecting_minimum_cost K ht size linear hx yK.2 yK.1.symm rankX ye.2.2 ye.2.1
  have xz := (restrict x z).trans <|
    intersecting_minimum_cost K ht size linear hx zK.2 zK.1.symm rankX ze.2.2 ze.2.1
  have yz := (restrict y z).trans <|
    minimum_pair_cost K ht size linear yK.2 zK.2 ne ye.2.2 ze.2.2
  rw [card_erase_of_mem hx] at cost
  have positive : 0 < K.card := card_pos.mpr ⟨x,hx⟩
  dsimp only at cutoff
  omega

end Erdos19Packing
