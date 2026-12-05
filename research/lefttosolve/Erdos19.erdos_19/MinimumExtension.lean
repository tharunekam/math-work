import MinimumMobileLines
import NeighborhoodCosts
import PencilCosts
import TripleBudget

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
    (cutoff : K.card + 2 * ((n - 1) / (t - 1) + (t - 1) * (t - 1)) + t * t ≤ 3 * n) :
    ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  by_contra bad
  obtain ⟨U, big, entry, hit⟩ := minimum_mobile_family K x c hx rankX ht size linear old bad
  let H (a b : Finset (Fin n)) := (a ∩ b).Nonempty
  have hxAll (i : Fin n) : ∃ A ∈ K.erase x, c A = i ∧ H x A := by
    have handles := (mobile_family K x c hx old bad).1
    obtain ⟨A, hA, col⟩ := handles i
    exact ⟨A,(mem_filter.mp hA).1,col,(mem_filter.mp hA).2⟩
  have mobileAll (a) (ha : a ∈ U) (i : Fin n) : ∃ A ∈ K.erase x, c A = i ∧ H a A := by
    obtain ⟨A, hA, meet, ai⟩ := hit a ha i
    exact ⟨A,hA,ai,meet⟩
  have pairCost (y : Finset (Fin n)) (uy : y ∈ U) :
      ((K.erase x).filter (fun A => H x A ∧ H y A)).card ≤
        (n - 1) / (t - 1) + (t - 1) * (t - 1) := by
    have ye := entry y uy
    have yK := mem_erase.mp ye.1
    have sub : (K.erase x).filter (fun A => H x A ∧ H y A) ⊆
        K.filter (fun A => H x A ∧ H y A) := by
      intro A hA
      exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩
    exact (card_le_card sub).trans <|
      intersecting_minimum_cost K ht size linear hx yK.2 yK.1.symm rankX ye.2.2 ye.2.1
  have positive : 0 < K.card := card_pos.mpr ⟨x,hx⟩
  have geometry := disjoint_or_common_pencil K U hx rankX (by omega)
    (fun _ hy => (entry _ hy).1) (fun y hy => (entry y hy).2.2)
    (fun y hy => (entry y hy).2.1) linear big
  rcases geometry with ⟨y, uy, z, uz, _, dis⟩ | ⟨p, px, center⟩
  · have cost := three_color_witness_triple_budget (K.erase x) c (H x) (H y) (H z)
      hxAll (mobileAll y uy) (mobileAll z uz)
    let W := (K.erase x).filter (fun A => H y A ∧ H z A)
    have yz := two_disjoint_transversals W y z dis
      (fun A hA B hB => linear A (mem_of_mem_erase (mem_filter.mp hA).1)
        B (mem_of_mem_erase (mem_filter.mp hB).1))
      (fun _ hA => (mem_filter.mp hA).2.1) (fun _ hA => (mem_filter.mp hA).2.2)
    rw [(entry y uy).2.2, (entry z uz).2.2] at yz
    have xy := pairCost y uy
    have xz := pairCost z uz
    dsimp only [W] at yz
    rw [card_erase_of_mem hx] at cost
    omega
  · have four : 2 * 2 ≤ t * t := Nat.mul_le_mul ht ht
    obtain ⟨y, uy, z, uz, ne⟩ := one_lt_card.mp (show 1 < U.card by omega)
    have ye := entry y uy
    have ze := entry z uz
    have yK := mem_erase.mp ye.1
    have zK := mem_erase.mp ze.1
    have cost := three_color_witness_triple_budget (K.erase x) c (H x) (H y) (H z)
      hxAll (mobileAll y uy) (mobileAll z uz)
    have pencil := pencil_pair_cost K (K.erase x) (erase_subset _ _) ht size linear
      hx yK.2 zK.2 yK.1.symm zK.1.symm ne rankX ye.2.2 ze.2.2 px (center y uy) (center z uz)
    have smaller : (t - 1) * (t - 1) ≤ t * t :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    dsimp only [H] at cost
    rw [card_erase_of_mem hx] at cost
    omega

end Erdos19Packing
