/-
SPDX-License-Identifier: Apache-2.0
At a monotone natural key, a large well-order either keeps its full
current budget in one child or offers the preceding budget at arbitrarily
large child labels. There is no bound on the tree height here.
-/
import W19NaturalFreedom
namespace W19BranchRank
open Ordinal Set

theorem finite_prefix_lt {V : Type} [LinearOrder V] [WellFoundedLT V]
    (key : V → ℕ) (hm : Monotone key) (θ : Ordinal.{0}) (hp : 0 < θ)
    (hpr : IsPrincipal (· + ·) θ) (hf : ∀ i, typeLT {v : V | key v = i} < θ)
    (b : ℕ) : typeLT {x : V | key x < b} < θ := by
  induction b with
  | zero =>
    have e : {x : V | key x < 0} = ∅ := by ext; simp
    rw [e]
    simpa using hp
  | succ b ih =>
    have h := W19PinningSquare.type_split_key_le {x : V | key x < b+1} key hm b
    have l : {x : V | x ∈ {v : V | key v < b+1} ∧ key x < b} = {x : V | key x < b} := by
      ext x; simp only [Set.mem_ofPred_eq]; omega
    have r : {x : V | x ∈ {v : V | key v < b+1} ∧ b ≤ key x} = {x : V | key x = b} := by
      ext x; simp only [Set.mem_ofPred_eq]; omega
    rw [l,r] at h
    exact h.trans_lt (hpr ih (hf b))

theorem rank_split {V : Type} [LinearOrder V] [WellFoundedLT V]
    (key : V → ℕ) (hm : Monotone key) (lo hi : Ordinal.{0}) (hl : 0 < lo) (hlh : lo < hi)
    (pl : IsPrincipal (· + ·) lo) (ph : IsPrincipal (· + ·) hi) (large : hi ≤ typeLT V) :
    (∃ i, hi ≤ typeLT {x : V | key x = i}) ∨
    (∀ b, ∃ i > b, lo ≤ typeLT {x : V | key x = i}) := by
  classical
  by_contra! h
  obtain ⟨all,b,hb⟩ := h
  let R : Set V := {x | b+1 ≤ key x}
  have tail : typeLT R ≤ lo := by
    apply W19PinningSuccessor.type_le_of_monotone_small_fibers lo hl pl
      (fun x : R => key x.1) (fun x y h => hm h)
    intro i
    rw [W19PinningLimit.type_subtype_filter R (fun v => key v=i)]
    by_cases e : b < i
    · exact (Ordinal.type_mono (fun _ h => h.2)).trans_lt (hb i e)
    · have he : {v : V | v ∈ R ∧ key v = i} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro v ⟨hv,hi⟩
        change b+1 ≤ key v at hv
        omega
      rw [he,Ordinal.type_eq_zero_of_empty]
      exact hl
  have cut := W19PinningSquare.type_split_key_le (Set.univ : Set V) key hm (b+1)
  have univ_eq : typeLT (Set.univ : Set V) = typeLT V := (OrderIso.Set.univ (α := V)).ordinalType_congr
  have left : {x : V | x ∈ (Set.univ : Set V) ∧ key x < b+1} = {x : V | key x < b+1} := by
    ext x; simp
  have right : {x : V | x ∈ (Set.univ : Set V) ∧ b+1 ≤ key x} = R := by
    ext x; simp [R]
  rw [univ_eq,left,right] at cut
  exact (not_le_of_gt (cut.trans_lt (ph (finite_prefix_lt key hm hi (hl.trans hlh) ph all _) (tail.trans_lt hlh)))) large

noncomputable abbrev power (n : ℕ) : Ordinal.{0} := (ω : Ordinal.{0}) ^ (n : Ordinal.{0})

theorem split {V : Type} [LinearOrder V] [WellFoundedLT V]
    (key : V → ℕ) (hm : Monotone key) (k : ℕ) (h : power (k+1) ≤ typeLT V) :
    (∃ i, power (k+1) ≤ typeLT {x : V | key x = i}) ∨
    (∀ b, ∃ i > b, power k ≤ typeLT {x : V | key x = i}) :=
  rank_split key hm _ _ (Ordinal.opow_pos _ Ordinal.omega0_pos)
    ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (Nat.cast_lt.mpr (Nat.lt_succ_self k)))
    (Ordinal.isPrincipal_add_omega0_opow _) (Ordinal.isPrincipal_add_omega0_opow _) h

end W19BranchRank
