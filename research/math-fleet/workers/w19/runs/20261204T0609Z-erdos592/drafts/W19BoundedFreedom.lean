/-
SPDX-License-Identifier: Apache-2.0

A below-alphabet branching extraction for fixed-length tuple slices in
length-first lexicographic well-orders. The tuple carrier and its order
instances are from @aliuyar1234's accepted Erdos 591 proof, OMA commit
618a8ba165fb9d0097808c5bf546444d1790f289, lines 359–376. The bounded
freedom predicate and order-type estimates here are independent.
-/
import W19FreedomBounds

namespace W19BoundedFreedom
open Ordinal Set W19FreedomBounds

abbrev Tuple (X : Type) : ℕ → Type
  | 0 => PUnit
  | n + 1 => X ×ₗ Tuple X n

instance tupleOrder (X : Type) [LinearOrder X] : ∀ n, LinearOrder (Tuple X n)
  | 0 => inferInstanceAs (LinearOrder PUnit)
  | n + 1 =>
    letI := tupleOrder X n
    inferInstanceAs (LinearOrder (X ×ₗ Tuple X n))

private theorem tupleWF' (X : Type) [LinearOrder X] [WellFoundedLT X] : ∀ n, WellFoundedLT (Tuple X n)
  | 0 => inferInstanceAs (WellFoundedLT PUnit)
  | n + 1 =>
    letI := tupleWF' X n
    inferInstanceAs (WellFoundedLT (X ×ₗ Tuple X n))

instance tupleWF (X : Type) [LinearOrder X] [WellFoundedLT X] (n : ℕ) : WellFoundedLT (Tuple X n) :=
  tupleWF' X n

abbrev row {A : Type} {n : ℕ} (S : Set (Tuple A (n+1))) (a : A) : Set (Tuple A n) :=
  W19PinningLimit.fiber S a

/-- `Free β n l S` permits a common skipped prefix before each split.
The family passed below a symbol is the actual suffix fiber of S. -/
def Free {A : Type} [LinearOrder A] [WellFoundedLT A] (β : Ordinal.{0}) :
    (n l : ℕ) → Set (Tuple A n) → Prop
  | _, 0, S => S.Nonempty
  | 0, _+1, _ => False
  | n+1, k+1, S => (∃ a, Free β n (k+1) (row S a)) ∨
      β ≤ typeLT {a : A | Free β n k (row S a)}

theorem free_zero {A : Type} [LinearOrder A] [WellFoundedLT A] (β : Ordinal.{0})
    (n : ℕ) (S : Set (Tuple A n)) : Free β n 0 S ↔ S.Nonempty := by
  cases n <;> rfl

/-- In the whole shortlex theorem `k+1` counts positive branching levels.
This sharper statement controls every individual length-n slice. -/
theorem slice_bound {A : Type} [LinearOrder A] [WellFoundedLT A]
    (a b : Ordinal.{0}) (hA : typeLT A = ω ^ a)
    (hα : 1 < ω ^ a) (hβ : 1 < ω ^ b) (hβα : ω ^ b < ω ^ a)
    (hmul : IsPrincipal (· * ·) (ω ^ a)) (n : ℕ) :
    ∀ (k : ℕ) (S : Set (Tuple A n)), ¬ Free (ω ^ b) n (k+1) S →
      typeLT S < B (ω ^ a) (ω ^ b) k n := by
  let α : Ordinal.{0} := ω ^ a
  let β : Ordinal.{0} := ω ^ b
  have ha0 : 0 < α := zero_lt_one.trans hα
  have hb0 : 0 < β := zero_lt_one.trans hβ
  induction n with
  | zero =>
    intro k S _
    have ht : typeLT (Tuple A 0) = 1 := Ordinal.type_eq_one_of_unique (α := PUnit.{1}) _
    have h1 : 1 ≤ α ^ k := Order.one_le_iff_pos.mpr (pow_pos ha0 _)
    exact ((Ordinal.type_set_le S).trans ht.le).trans_lt
      (h1.trans_lt (B_above_base ha0 hβ k 0))
  | succ n ih =>
    intro k S hn
    let J : Set A := {i | Free β n k (row S i)}
    have hskip (i : A) : ¬ Free β n (k+1) (row S i) :=
      fun hi => hn (Or.inl ⟨i,hi⟩)
    have hJ : typeLT J < β := lt_of_not_ge (fun hi => hn (Or.inr hi))
    let Good : Set (A ×ₗ Tuple A n) := {p | p ∈ S ∧ (ofLex p).1 ∈ J}
    let Bad : Set (A ×ₗ Tuple A n) := {p | p ∈ S ∧ (ofLex p).1 ∉ J}
    have hg (i : A) : W19PinningLimit.fiber Good i ⊆ row S i := fun _ hx => hx.1
    have hb (i : A) : W19PinningLimit.fiber Bad i ⊆ row S i := fun _ hx => hx.1
    have hgood : typeLT Good < B α β k (n+1) := by
      calc
        typeLT Good ≤ B α β k n * typeLT J :=
          type_restricted_product_le Good J _ (fun _ h => h.2) (fun i _ =>
            (Ordinal.type_mono (hg i)).trans (ih k (row S i) (hskip i)).le)
        _ ≤ B α β k n * β := mul_le_mul_of_nonneg_left hJ.le (zero_le _)
        _ < B α β k (n+1) := B_rich_lt ha0 hβ k n
    have hbad : typeLT Bad < B α β k (n+1) := by
      cases k with
      | zero =>
        have he : Bad = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro p hp
          exact hp.2 ((free_zero β n (row S (ofLex p).1)).mpr ⟨(ofLex p).2,hp.1⟩)
        rw [he, Ordinal.type_eq_zero_of_empty]
        exact zero_lt_one.trans (by simpa only [pow_zero] using B_above_base ha0 hβ 0 (n+1))
      | succ j =>
        have hrows (i : A) : typeLT (W19PinningLimit.fiber Bad i) ≤ B α β j n := by
          by_cases hi : i ∈ J
          · have he : W19PinningLimit.fiber Bad i = ∅ := by
              apply Set.eq_empty_iff_forall_notMem.mpr
              intro p hp
              exact hp.2 hi
            rw [he]
            exact (Ordinal.type_eq_zero_iff_isEmpty.mpr inferInstance).le.trans (zero_le _)
          · exact (Ordinal.type_mono (hb i)).trans (ih j (row S i) hi).le
        calc
          typeLT Bad ≤ B α β j n * typeLT A := W19PinningLimit.type_subset_product_le Bad _ hrows
          _ = α ^ (j+1) := by rw [hA]; exact B_absorb hα hb0 hmul hβα j n
          _ < B α β (j+1) (n+1) := B_above_base ha0 hβ (j+1) (n+1)
    obtain ⟨d,hd⟩ := B_is_omegaPower a b k (n+1)
    rw [hd]
    exact type_lt_of_two_parts S (fun p => (ofLex p).1 ∈ J) d
      (hgood.trans_eq hd) (hbad.trans_eq hd)

/-- Exact shortlex interface: the length rank is monotone and each of its
fibers fits into the specified actual tuple slice in lexicographic order.
The statement therefore applies to an arbitrary isomorphic representation
of a shortlex family. -/
theorem exists_free_slice {A V : Type} [LinearOrder A] [WellFoundedLT A]
    [LinearOrder V] [WellFoundedLT V] (a b : Ordinal.{0}) (hA : typeLT A = ω ^ a)
    (hα : 1 < ω ^ a) (hβ : 1 < ω ^ b) (hβα : ω ^ b < ω ^ a)
    (hmul : IsPrincipal (· * ·) (ω ^ a)) (len : V → ℕ) (hlen : Monotone len)
    (slices : (n : ℕ) → Set (Tuple A n))
    (hfit : ∀ n, typeLT {x : V | len x = n} ≤ typeLT (slices n))
    (k : ℕ) (hlarge : (ω ^ a) ^ (k+1) < typeLT V) :
    ∃ n, Free (ω ^ b) n (k+1) (slices n) := by
  by_contra! hn
  apply (not_le_of_gt hlarge)
  have hα0 : 0 < ω ^ a := zero_lt_one.trans hα
  have hpr : IsPrincipal (· + ·) ((ω ^ a) ^ (k+1)) := by
    rw [omegaPower_natPow]
    exact Ordinal.isPrincipal_add_omega0_opow _
  apply W19PinningSuccessor.type_le_of_monotone_small_fibers _ (pow_pos hα0 _) hpr len hlen
  intro n
  exact (hfit n).trans_lt ((slice_bound a b hA hα hβ hβα hmul n k (slices n) (hn n)).trans
    (B_below_next hα hmul hβα k n))

end W19BoundedFreedom
