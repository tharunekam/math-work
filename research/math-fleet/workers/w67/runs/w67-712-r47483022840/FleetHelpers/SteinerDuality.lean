import FleetHelpers.CoveringDuality
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact upper and lower witnesses for finite extremal problems from Steiner systems. -/

namespace FleetHelpers.SteinerDuality

open Finset FleetHelpers.CoveringDuality

/-- Count incidences of t-point sets with blocks of a uniform family by either projection. -/
theorem incidence (n d t : ℕ) (D : Family n) (du : D.IsUniform d) :
    (∑ T ∈ (univ : Finset (Fin n)).powersetCard t, (D.filter fun B => T ⊆ B).card) =
      D.card * d.choose t := by
  let P := (univ : Finset (Fin n)).powersetCard t
  have col (B : Finset (Fin n)) (hB : B ∈ D) :
      (∑ T ∈ P, if T ⊆ B then (1 : ℕ) else 0) = d.choose t := by
    have eq : P.filter (fun T => T ⊆ B) = B.powersetCard t := by
      ext T
      constructor
      · intro ht
        exact mem_powersetCard.mpr ⟨(mem_filter.mp ht).2,
          (mem_powersetCard.mp (mem_filter.mp ht).1).2⟩
      · intro ht
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,hs⟩
    rw [← sum_filter,eq,← card_eq_sum_ones,card_powersetCard,du B hB]
  calc
    _ = ∑ T ∈ P, ∑ B ∈ D, if T ⊆ B then 1 else 0 := by simp only [card_filter, P]
    _ = ∑ B ∈ D, ∑ T ∈ P, if T ⊆ B then 1 else 0 := sum_comm
    _ = ∑ _B ∈ D, d.choose t := sum_congr rfl col
    _ = _ := by simp

theorem cover_inequality {n d t : ℕ} (D : Family n) (du : D.IsUniform d) (hc : Covers t D) :
    n.choose t ≤ D.card * d.choose t := by
  rw [← incidence n d t D du]
  let P := (univ : Finset (Fin n)).powersetCard t
  have lb : (∑ _T ∈ P, 1) ≤ ∑ T ∈ P, (D.filter fun B => T ⊆ B).card :=
    sum_le_sum fun T hT => by
      obtain ⟨B,hB,inside⟩ := hc T (mem_powersetCard.mp hT).2
      exact card_pos.mpr ⟨B,mem_filter.mpr ⟨hB,inside⟩⟩
  simpa [P] using lb

/-- A Steiner system on the vertex set is a minimum covering, giving equality
for the registered finite extremal problem with complementary parameters. -/
theorem extremal_of_unique_cover {n r k : ℕ} (hrk : r ≤ k) (hkn : k ≤ n)
    (D : Family n) (du : D.IsUniform (n-r))
    (unique : ∀ T ∈ (univ : Finset (Fin n)).powersetCard (n-k),
      (D.filter fun B => T ⊆ B).card = 1) :
    Hypergraph.cliqueExtremalNumber n r k = n.choose r - D.card := by
  have hc : Covers (n-k) D := by
    intro T size
    have hu := unique T (mem_powersetCard.mpr ⟨subset_univ _,size⟩)
    obtain ⟨B,hB⟩ := card_pos.mp (show 0 < (D.filter fun B => T ⊆ B).card by omega)
    exact ⟨B,(mem_filter.mp hB).1,(mem_filter.mp hB).2⟩
  have count := incidence n (n-r) (n-k) D du
  have eq : n.choose (n-k) = D.card * (n-r).choose (n-k) := by
    rw [← count]
    rw [sum_congr rfl unique]
    simp
  obtain ⟨existsMin,lowerBound⟩ := least_cover_size hrk hkn
  obtain ⟨M,mu,mc,mcard⟩ := existsMin
  have inequality := cover_inequality M mu mc
  rw [eq] at inequality
  have pos : 0 < (n-r).choose (n-k) := Nat.choose_pos (by omega)
  have le : D.card ≤ M.card := Nat.le_of_mul_le_mul_right inequality pos
  have upper : n.choose r - Hypergraph.cliqueExtremalNumber n r k ≤ D.card :=
    lowerBound ⟨D,du,hc,rfl⟩
  obtain ⟨H,hu,_,size⟩ := FleetHelpers.exists_cliqueExtremalNumber_family n hrk
  have sub : H ⊆ (univ : Finset (Fin n)).powersetCard r :=
    fun e he => mem_powersetCard.mpr ⟨subset_univ _,hu e he⟩
  have cap : Hypergraph.cliqueExtremalNumber n r k ≤ n.choose r := by
    simpa only [card_powersetCard, card_univ, Fintype.card_fin, size] using card_le_card sub
  omega

end FleetHelpers.SteinerDuality
