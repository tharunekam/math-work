import Mathlib

open Finset

namespace Erdos19Packing

/-- A pair of disjoint transversals indexes a linear family by ordered pairs
of points. The members of the family may have different cardinalities. -/
theorem two_disjoint_transversals {n : ℕ} (U : Finset (Finset (Fin n)))
    (A B : Finset (Fin n)) (hd : Disjoint A B)
    (linear : ∀ C ∈ U, ∀ D ∈ U, C ≠ D → (C ∩ D).card ≤ 1)
    (hitsA : ∀ C ∈ U, (A ∩ C).Nonempty) (hitsB : ∀ C ∈ U, (B ∩ C).Nonempty) :
    U.card ≤ A.card * B.card := by
  classical
  let select (T C : Finset (Fin n)) (h : (T ∩ C).Nonempty) : Fin n := h.choose
  -- Use the subtype of actual members, so a point exists even when n = 0.
  let f : U → ↥(A ×ˢ B) := fun C =>
    ⟨(select A C.val (hitsA C.val C.property), select B C.val (hitsB C.val C.property)),
      mem_product.mpr ⟨(mem_inter.mp (hitsA C.val C.property).choose_spec).1,
        (mem_inter.mp (hitsB C.val C.property).choose_spec).1⟩⟩
  have injective : Function.Injective f := by
    intro C D eqn
    apply Subtype.ext
    by_contra hne
    have pairEq := congrArg Subtype.val eqn
    have aEq : select A C.val (hitsA C.val C.property) =
        select A D.val (hitsA D.val D.property) := congrArg Prod.fst pairEq
    have bEq : select B C.val (hitsB C.val C.property) =
        select B D.val (hitsB D.val D.property) := congrArg Prod.snd pairEq
    have ac := mem_inter.mp (hitsA C.val C.property).choose_spec
    have ad := mem_inter.mp (hitsA D.val D.property).choose_spec
    have bc := mem_inter.mp (hitsB C.val C.property).choose_spec
    have bd := mem_inter.mp (hitsB D.val D.property).choose_spec
    have bound := card_le_one.mp (linear C.val C.property D.val D.property hne)
    have a : select A C.val (hitsA C.val C.property) ∈ C.val ∩ D.val :=
      mem_inter.mpr ⟨ac.2, aEq.symm ▸ ad.2⟩
    have b : select B C.val (hitsB C.val C.property) ∈ C.val ∩ D.val :=
      mem_inter.mpr ⟨bc.2, bEq.symm ▸ bd.2⟩
    have same := bound _ a _ b
    have inB : select A C.val (hitsA C.val C.property) ∈ B := by
      rw [same]
      exact bc.1
    exact disjoint_left.mp hd ac.1 inB
  simpa only [Fintype.card_coe, card_product] using Fintype.card_le_of_injective f injective

/-- At the high-rank cutoff two disjoint rank-r transversals rule out exactly
2r leaders in a deficient packing, including a nonuniform packing. -/
theorem more_than_twice_rank {n r k : ℕ} (U : Finset (Finset (Fin n)))
    (A B : Finset (Fin n)) (hd : Disjoint A B)
    (hA : A.card = r) (hB : B.card = r) (hr : 3 ≤ r)
    (hn : 2 * r * r - r ≤ n) (deficiency : n < U.card + k)
    (linear : ∀ C ∈ U, ∀ D ∈ U, C ≠ D → (C ∩ D).card ≤ 1)
    (hitsA : ∀ C ∈ U, (A ∩ C).Nonempty) (hitsB : ∀ C ∈ U, (B ∩ C).Nonempty) :
    2 * r < k := by
  have size := two_disjoint_transversals U A B hd linear hitsA hitsB
  rw [hA, hB] at size
  have hrr : 3 * r ≤ r * r := Nat.mul_le_mul_right r hr
  have twice : 2 * r * r = 2 * (r * r) := Nat.mul_assoc _ _ _
  omega

end Erdos19Packing
