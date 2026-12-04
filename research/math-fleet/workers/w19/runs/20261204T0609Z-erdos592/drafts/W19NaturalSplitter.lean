/- SPDX-License-Identifier: Apache-2.0
A monotone countable partition with strictly smaller well-ordered fibers.
Each proper nontrivial countable order can therefore be unfolded into a
well-founded tree of natural choices.
-/
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Data.Set.Countable
namespace W19NaturalSplitter
open Ordinal Set
theorem split (A : Type) [LinearOrder A] [WellFoundedLT A] [Countable A] (hbig : 1 < typeLT A) :
    ∃ q : A → ℕ, Monotone q ∧ ∀ i, typeLT {x : A | q x=i} < typeLT A := by
  classical
  by_cases hm : ∃ z : A, ∀ x, x≤z
  · obtain ⟨z,hz⟩ := hm
    let q : A → ℕ := fun x => if x=z then 1 else 0
    have mono : Monotone q := by
      intro x y h
      by_cases hx : x=z
      · have hy : y=z := le_antisymm (hz _) (hx ▸ h)
        simp [q,hx,hy]
      · simp [q,hx]
    refine ⟨q,mono,?_⟩
    intro i
    by_cases hi : i=0
    · have sub : {x : A | q x=i} ⊆ Iio z := by
        intro x hw
        apply lt_of_le_of_ne (hz _)
        intro e
        have : q x = i := hw
        simp [q,e,hi] at this
      apply (Ordinal.type_mono sub).trans_lt
      rw [Ordinal.type_Iio_lt]; exact Ordinal.typein_lt_type _ _
    · have sub : {x : A | q x=i} ⊆ {z} := by
        intro x hw
        by_contra h
        have hx : x ≠ z := h
        have eq : q x=i := hw
        simp [q,hx,Ne.symm hi] at eq
      have ht : typeLT ({z} : Set A) = 1 := Ordinal.type_eq_one_of_unique _
      exact (Ordinal.type_mono sub).trans_lt (ht ▸ hbig)
  · haveI : Nonempty A := Ordinal.type_ne_zero_iff_nonempty.mp (ne_of_gt (lt_trans zero_lt_one hbig))
    obtain ⟨e,he⟩ := exists_surjective_nat A
    have covers (x : A) : ∃ i, x ≤ e i := by
      obtain ⟨i,hi⟩ := he x; exact ⟨i,hi ▸ le_rfl⟩
    let q : A → ℕ := fun x => Nat.find (covers x)
    have bound (x : A) : x ≤ e (q x) := Nat.find_spec (covers x)
    refine ⟨q,fun x y h => Nat.find_min' (covers x) (h.trans (bound y)),?_⟩
    intro i
    obtain ⟨z,hz⟩ : ∃ z : A, e i < z := by
      by_contra! h
      exact hm ⟨e i,h⟩
    have sub : {x : A | q x=i} ⊆ Iio z := by
      intro x hx
      have hh := bound x
      rw [show q x=i from hx] at hh
      exact hh.trans_lt hz
    apply (Ordinal.type_mono sub).trans_lt
    rw [Ordinal.type_Iio_lt]; exact Ordinal.typein_lt_type _ _
end W19NaturalSplitter
