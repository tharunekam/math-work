import Mathlib

open Finset

namespace Erdos19Packing

/-- In a linear family outside X, each ordered pair of distinct outside
points belongs to at most one line. -/
theorem outside_ordered_pair_bound {n t : ℕ} (D : Finset (Finset (Fin n)))
    (X : Finset (Fin n)) (rankX : X.card = t)
    (outside : ∀ A ∈ D, Disjoint X A)
    (linear : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) :
    ∑ A ∈ D, A.offDiag.card ≤ (n - t) * (n - t - 1) := by
  classical
  let U := (univ : Finset (Fin n)) \ X
  have separate : (D : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.offDiag) := by
    intro A hA B hB ne
    apply disjoint_left.mpr
    intro q qa qb
    obtain ⟨aA,bA,ab⟩ := mem_offDiag.mp qa
    obtain ⟨aB,bB,_⟩ := mem_offDiag.mp qb
    exact ab (card_le_one.mp (linear A hA B hB ne) q.1 (mem_inter.mpr ⟨aA,aB⟩)
      q.2 (mem_inter.mpr ⟨bA,bB⟩))
  have sub : D.biUnion (fun A => A.offDiag) ⊆ U.offDiag := by
    intro q hq
    obtain ⟨A, hA, hqA⟩ := mem_biUnion.mp hq
    obtain ⟨aA,bA,ab⟩ := mem_offDiag.mp hqA
    have out {v : Fin n} (hv : v ∈ A) : v ∈ U :=
      mem_sdiff.mpr ⟨mem_univ _, fun hx => disjoint_left.mp (outside A hA) hx hv⟩
    exact mem_offDiag.mpr ⟨out aA, out bA, ab⟩
  have ucard : U.card = n - t := by
    rw [show U = (univ : Finset (Fin n)) \ X from rfl,
      card_sdiff_of_subset (subset_univ X), card_univ, Fintype.card_fin, rankX]
  calc
    _ = (D.biUnion (fun A => A.offDiag)).card := (card_biUnion separate).symm
    _ ≤ U.offDiag.card := card_le_card sub
    _ = _ := by rw [offDiag_card, ucard, Nat.mul_sub_one]

/-- The total size u of the lines outside X satisfies a quadratic bound,
without any uniformity or minimum-rank assumption on the lines. -/
theorem disjoint_pair_mass {n t : ℕ} (D : Finset (Finset (Fin n)))
    (X : Finset (Fin n)) (rankX : X.card = t)
    (outside : ∀ A ∈ D, Disjoint X A)
    (linear : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≤ 1) :
    let u := ∑ A ∈ D, A.card
    u * u ≤ D.card * ((n - t) * (n - t - 1) + u) := by
  classical
  let u := ∑ A ∈ D, A.card
  change u * u ≤ D.card * ((n - t) * (n - t - 1) + u)
  have cs : u ^ 2 ≤ D.card * ∑ A ∈ D, A.card ^ 2 := by
    simpa using (sum_mul_sq_le_sq_mul_sq (R := ℕ) D 1 (fun A => A.card))
  have squares : ∑ A ∈ D, A.card ^ 2 = (∑ A ∈ D, A.offDiag.card) + u := by
    dsimp only [u]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro A _
    rw [sq, offDiag_card, Nat.sub_add_cancel (Nat.le_mul_self A.card)]
  have pairs := outside_ordered_pair_bound D X rankX outside linear
  rw [squares, sq] at cs
  exact cs.trans (Nat.mul_le_mul_left D.card (Nat.add_le_add_right pairs u))

end Erdos19Packing
