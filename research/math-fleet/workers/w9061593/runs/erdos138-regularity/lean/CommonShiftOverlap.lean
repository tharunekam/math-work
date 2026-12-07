import Mathlib

namespace E138Regularity.Higher
open Finset
open scoped BigOperators
open Classical

noncomputable def shiftedOverlap {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (u : G) : Finset G := A.filter (fun x => u+x∈B)

theorem sum_shiftedOverlap {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) : ∑ u:G, (shiftedOverlap A B u).card = A.card*B.card := by
  classical
  have rows (u:G) : (shiftedOverlap A B u).card =
      ∑ x∈A, if u+x∈B then 1 else 0 := by simp [shiftedOverlap, Finset.sum_boole]
  have cols (x:G) : (∑ u:G, if u+x∈B then (1:ℕ) else 0)=B.card := by
    calc
      _ = ∑ u:G, if u∈B then 1 else 0 :=
        Fintype.sum_equiv (Equiv.addRight x) _ _ (fun _ => rfl)
      _ = _ := by simp [Finset.sum_boole]
  simp_rw [rows]
  rw [Finset.sum_comm]
  simp [cols]

theorem exists_large_shiftedOverlap {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) : ∃ u:G, A.card*B.card ≤ Fintype.card G*(shiftedOverlap A B u).card := by
  classical
  by_contra! small
  have bad := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset G)) univ_nonempty
    (fun u _ => small u)
  rw [← Finset.mul_sum, sum_shiftedOverlap] at bad
  simpa [nsmul_eq_mul] using bad

/-- Three translations can use the same coordinate source. This exact count is
independent of the sizes or overlap pattern of the original coordinate sets. -/
theorem three_shift_common_domain {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B C : Finset G) :
    ∃ (u v:G) (D:Finset G), A.card*B.card*C.card ≤ (Fintype.card G)^2*D.card ∧
      ∀ x∈D, x∈A ∧ u+x∈B ∧ v+x∈C := by
  classical
  obtain ⟨u,hu⟩ := exists_large_shiftedOverlap A B
  obtain ⟨v,hv⟩ := exists_large_shiftedOverlap (shiftedOverlap A B u) C
  refine ⟨u,v,shiftedOverlap (shiftedOverlap A B u) C v,?_,?_⟩
  · calc
      _ ≤ ((Fintype.card G)*(shiftedOverlap A B u).card)*C.card := Nat.mul_le_mul_right _ hu
      _ = (Fintype.card G)*((shiftedOverlap A B u).card*C.card) := by ring
      _ ≤ (Fintype.card G)*((Fintype.card G)*(shiftedOverlap (shiftedOverlap A B u) C v).card) :=
        Nat.mul_le_mul_left _ hv
      _ = _ := by ring
  · intro x hx
    obtain ⟨h1,hC⟩ := mem_filter.mp hx
    obtain ⟨hA,hB⟩ := mem_filter.mp h1
    exact ⟨hA,hB,hC⟩

end E138Regularity.Higher
