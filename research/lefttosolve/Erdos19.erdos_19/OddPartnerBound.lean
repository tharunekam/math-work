import PartnerDefects
import OddInternalPartner

open Finset

namespace Erdos19Packing

/-- In a linear family, globally swapping all pairs leaves enough exceptional
point-color positions to accommodate at most n internally colored odd supports. -/
theorem odd_supports_le_of_partners {n : ℕ} (K : Finset (Finset (Fin n)))
    (mate : Fin n → Fin n → Fin n)
    (pairing : ∀ u v : Fin n, u ≠ v → ∃ k : Fin n, mate k u = v ∧ mate k v = u)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (internal : ∀ A ∈ K, 3 ≤ A.card →
      ∃ k : Fin n, ∀ x ∈ A, mate k x ∈ A ∧ mate k x ≠ x) :
    (K.filter fun A => 3 ≤ A.card ∧ Odd A.card).card ≤ n := by
  classical
  let O := K.filter (fun A => 3 ≤ A.card ∧ Odd A.card)
  have witness (A : O) : ∃ (k x : Fin n), x ∈ A.val ∧ mate k x ∈ A.val ∧
      mate k x ≠ x ∧ mate k (mate k x) ≠ x := by
    obtain ⟨inK,size,odd⟩ := mem_filter.mp A.property
    obtain ⟨k,cert⟩ := internal A.val inK size
    obtain ⟨x,hx,broken⟩ := exists_broken_partner A.val (mate k) odd
      (fun y hy => (cert y hy).1) (fun y hy => (cert y hy).2)
    exact ⟨k,x,hx,(cert x hx).1,(cert x hx).2,broken⟩
  choose color point member partner free broken using witness
  have separate : Function.Injective point := by
    intro A B same
    by_contra ne
    have different : A.val ≠ B.val := fun eqn => ne (Subtype.ext eqn)
    have tag := unique_broken_partner mate pairing (point A) (color A) (color B)
      (broken A) (by rw [same]; exact broken B)
    have inB : point A ∈ B.val := by rw [same]; exact member B
    have mateB : mate (color A) (point A) ∈ B.val := by
      rw [same,tag]
      exact partner B
    have cap := linear A.val (mem_filter.mp A.property).1 B.val (mem_filter.mp B.property).1 different
    exact free A (card_le_one.mp cap _ (mem_inter.mpr ⟨partner A,mateB⟩) _
      (mem_inter.mpr ⟨member A,inB⟩))
  simpa only [Fintype.card_coe, Fintype.card_fin, O] using Fintype.card_le_of_injective point separate

end Erdos19Packing
