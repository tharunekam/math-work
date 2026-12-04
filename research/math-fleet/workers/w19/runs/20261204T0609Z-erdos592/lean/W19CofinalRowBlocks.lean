/- SPDX-License-Identifier: Apache-2.0
A subset of the first limit carrier has full order type iff its individual
height slices contain bounded initial blocks of arbitrarily high finite
tower rank. The tests can require arbitrarily late heights.
-/
import W19JointOmegaRows
namespace W19CofinalRowBlocks
open Ordinal Set W19OmegaRows
noncomputable section
abbrev Slice (S : Set Carrier) (i : ℕ) := {x : S | height x.val = i}

private theorem normal : Order.IsNormal (fun b : Ordinal.{0} => (ω : Ordinal) ^ ((ω : Ordinal) ^ b)) :=
  (Ordinal.isNormal_opow Ordinal.one_lt_omega0).comp (Ordinal.isNormal_opow Ordinal.one_lt_omega0)

theorem slice_le (S : Set Carrier) (i : ℕ) : typeLT (Slice S i) ≤ rank i := by
  let f (x : Slice S i) : {v : Carrier | W19LimitAlphabetSum.key v = i} := ⟨x.1.1,x.2⟩
  exact (W19NeighborhoodPruning.monoBound f (fun _ _ h => h)).trans_eq
    ((W19LimitAlphabetSum.fiber (Nest ℕ) i).trans (level_type i))

theorem full_iff (S : Set Carrier) : typeLT S = target ↔
    ∀ n, ∃ i, rank n ≤ typeLT (Slice S i) := by
  constructor
  · intro eq n
    by_contra! small
    have hm : Monotone (fun x : S => height x.1) := by
      intro x y h
      rcases Sigma.Lex.le_def.mp (show x.val ≤ y.val from h) with h|⟨h,_⟩
      · exact h.le
      · exact h.le
    have h := W19PinningSuccessor.type_le_of_monotone_small_fibers (rank n)
      (Ordinal.opow_pos _ Ordinal.omega0_pos) (Ordinal.isPrincipal_add_omega0_opow _)
      (fun x : S => height x.1) hm small
    exact (not_lt_of_ge (eq.ge.trans h)) (normal.strictMono (Ordinal.natCast_lt_omega0 n))
  · intro high
    apply le_antisymm ((Ordinal.type_set_le S).trans_eq carrier_type)
    apply (normal.le_iff_forall_le Ordinal.isSuccLimit_omega0).mpr
    intro b hb
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hb
    obtain ⟨i,hi⟩ := high n
    exact hi.trans (Ordinal.type_set_le _)

theorem bounded_iff (S : Set Carrier) : typeLT S = target ↔
    ∀ n k : ℕ, ∃ i ≥ k, ∃ z : Slice S i, typeLT (Set.Iio z) = rank n := by
  constructor
  · intro full n k
    let m := max n k + 1
    obtain ⟨i,hi⟩ := (full_iff S).mp full m
    have tr : StrictMono rank := fun _ _ h => normal.strictMono (Nat.cast_lt.mpr h)
    have hi' := (tr.le_iff_le).mp (hi.trans (slice_le S i))
    have hn : n < m := Nat.lt_succ_of_le (le_max_left _ _)
    have hk : k ≤ m := (le_max_right _ _).trans (Nat.le_succ _)
    obtain ⟨z,hz⟩ := Ordinal.typein_surj ((· < ·) : Slice S i → Slice S i → Prop) ((tr hn).trans_le hi)
    exact ⟨i,hk.trans hi',z,(Ordinal.type_Iio_lt z).trans hz⟩
  · intro h
    apply (full_iff S).mpr
    intro n
    obtain ⟨i,_,z,hz⟩ := h n 0
    exact ⟨i,hz.ge.trans (Ordinal.type_set_le _)⟩
end
end W19CofinalRowBlocks
