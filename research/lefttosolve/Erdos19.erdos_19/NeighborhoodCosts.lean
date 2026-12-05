import TwoUniversalLines
import DisjointTransversals

open Finset

namespace Erdos19Packing

/-- The number of family members meeting both of two intersecting lines
of minimum rank t. Other members can have arbitrary size at least t. -/
theorem intersecting_minimum_cost {n t : ℕ} (K : Finset (Finset (Fin n)))
    (ht : 2 ≤ t) (size : ∀ A ∈ K, t ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {x y : Finset (Fin n)} (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y)
    (rankX : x.card = t) (rankY : y.card = t) (meet : (x ∩ y).Nonempty) :
    (K.filter (fun A => (x ∩ A).Nonempty ∧ (y ∩ A).Nonempty)).card ≤
      (n - 1) / (t - 1) + (t - 1) * (t - 1) := by
  classical
  let W := K.filter (fun A => (x ∩ A).Nonempty ∧ (y ∩ A).Nonempty)
  have xn : x.Nonempty := card_pos.mp (by omega)
  have yn : y.Nonempty := card_pos.mp (by omega)
  have xw : x ∈ W := mem_filter.mpr ⟨hx, by simpa using xn, by simpa [inter_comm] using meet⟩
  have yw : y ∈ W := mem_filter.mpr ⟨hy, meet, by simpa using yn⟩
  obtain ⟨v,hv⟩ := meet
  have bound := common_neighborhood_budget W ht (fun A hA => size A (mem_filter.mp hA).1)
    (fun A hA B hB => linear A (mem_filter.mp hA).1 B (mem_filter.mp hB).1)
    xw yw ne (mem_inter.mp hv).1 (mem_inter.mp hv).2
    (fun A hA => (mem_filter.mp hA).2.1) (fun A hA => (mem_filter.mp hA).2.2)
  simpa only [rankX, rankY] using bound

/-- A single bound covering both relative positions of the two lines. -/
theorem minimum_pair_cost {n t : ℕ} (K : Finset (Finset (Fin n)))
    (ht : 2 ≤ t) (size : ∀ A ∈ K, t ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {x y : Finset (Fin n)} (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y)
    (rankX : x.card = t) (rankY : y.card = t) :
    (K.filter (fun A => (x ∩ A).Nonempty ∧ (y ∩ A).Nonempty)).card ≤
      max ((n - 1) / (t - 1) + (t - 1) * (t - 1)) (t * t) := by
  classical
  by_cases meet : (x ∩ y).Nonempty
  · exact (intersecting_minimum_cost K ht size linear hx hy ne rankX rankY meet).trans
      (le_max_left _ _)
  let W := K.filter (fun A => (x ∩ A).Nonempty ∧ (y ∩ A).Nonempty)
  have dis : Disjoint x y := by
    by_contra h
    exact meet (not_disjoint_iff_nonempty_inter.mp h)
  have cap := two_disjoint_transversals W x y dis
    (fun A hA B hB => linear A (mem_filter.mp hA).1 B (mem_filter.mp hB).1)
    (fun A hA => (mem_filter.mp hA).2.1) (fun A hA => (mem_filter.mp hA).2.2)
  rw [rankX,rankY] at cap
  exact cap.trans (le_max_right _ _)

end Erdos19Packing
