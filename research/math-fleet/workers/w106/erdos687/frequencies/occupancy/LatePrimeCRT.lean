module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace Fleet687.LatePrime
open scoped BigOperators

/-- Averaging a single deletion over the whole finite residue space. -/
theorem sum_single_deletion {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : ℕ → ℕ) :
    (∑ z : α, f (S.erase z).card) =
      (Fintype.card α - S.card) * f S.card + S.card * f (S.card - 1) := by
  have inS : (∑ z ∈ S, f (S.erase z).card) = S.card * f (S.card - 1) := by
    calc
      _ = ∑ _z ∈ S, f (S.card - 1) :=
        Finset.sum_congr rfl (fun z hz => by rw [Finset.card_erase_of_mem hz])
      _ = _ := by simp
  have outside : (∑ z ∈ (Finset.univ \ S), f (S.erase z).card) =
      (Fintype.card α - S.card) * f S.card := by
    calc
      _ = ∑ _z ∈ (Finset.univ \ S), f S.card :=
        Finset.sum_congr rfl (fun z hz => by rw [Finset.erase_eq_of_notMem (Finset.mem_sdiff.mp hz).2])
      _ = _ := by simp [Finset.card_sdiff_of_subset S.subset_univ]
  rw [← Finset.sum_sdiff S.subset_univ, outside, inS]

/-- All unblocked offsets live in a single interval of length at most q. -/
private theorem offset_injective (q : ℕ) {S : Finset ℕ} (small : ∀ j ∈ S, j < q) :
    Set.InjOn (fun j : ℕ => (j : ZMod q)) S := by
  intro j hj k hk equal
  have same := congrArg (ZMod.val : ZMod q → ℕ) equal
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (small j hj), Nat.mod_eq_of_lt (small k hk)] using same

/-- For a fixed old shift a, all q extensions have starts a + rN. Each offset
survives exactly when its translated residue is nonzero modulo q. -/
theorem sum_over_coprime_lifts {q : ℕ} [NeZero q] (N : ℕ) (cop : N.Coprime q)
    (a : ZMod q) (S : Finset ℕ) (small : ∀ j ∈ S, j < q) (f : ℕ → ℕ) :
    (∑ r : ZMod q, f (S.filter (fun j : ℕ => (j : ZMod q) + (a + r * N) ≠ 0)).card) =
      (q - S.card) * f S.card + S.card * f (S.card - 1) := by
  let T := S.image (fun j : ℕ => (j : ZMod q))
  let e : Equiv.Perm (ZMod q) :=
    ((ZMod.unitOfCoprime N cop).mulRight.trans (Equiv.addLeft a)).trans (Equiv.neg _)
  have he (r : ZMod q) : e r = -(a + r * N) := rfl
  have size : T.card = S.card := Finset.card_image_of_injOn (offset_injective q small)
  have counts (r : ZMod q) :
      (S.filter (fun j : ℕ => (j : ZMod q) + (a + r * N) ≠ 0)).card = (T.erase (e r)).card := by
    let P := fun j : ZMod q => j + (a + r * N) ≠ 0
    have same : T.filter P = T.erase (e r) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, P, he, Ne, ← eq_neg_iff_add_eq_zero]
      exact and_comm
    rw [← same, Finset.filter_image]
    exact (Finset.card_image_of_injOn ((offset_injective q small).mono (Finset.filter_subset _ _))).symm
  calc
    _ = ∑ r : ZMod q, f (T.erase (e r)).card := Finset.sum_congr rfl (fun r _ => congrArg f (counts r))
    _ = ∑ z : ZMod q, f (T.erase z).card := Equiv.sum_comp e (fun z => f (T.erase z).card)
    _ = _ := by rw [sum_single_deletion, ZMod.card, size]

/-- The exact distributional identity in terms of integer gcd tests on both moduli.
The start of a lifted window is a + rN, with r ranging once through the q lifts. -/
theorem prime_window_lift {q : ℕ} [NeZero q] (hq : q.Prime) (N a : ℕ)
    (cop : N.Coprime q) (sites : Finset ℕ) (short : ∀ j ∈ sites, j < q) (f : ℕ → ℕ) :
    let k := (sites.filter fun j => (j + a).Coprime N).card
    (∑ r : ZMod q, f (sites.filter (fun j => (j + a + r.val * N).Coprime (N * q))).card) =
      (q - k) * f k + k * f (k - 1) := by
  let S := sites.filter (fun j => (j + a).Coprime N)
  have small (j : ℕ) (hj : j ∈ S) : j < q := short j (Finset.mem_filter.mp hj).1
  have match_lift (r : ZMod q) :
      sites.filter (fun j => (j + a + r.val * N).Coprime (N * q)) =
      S.filter (fun j : ℕ => (j : ZMod q) + (a + r * N) ≠ 0) := by
    ext j
    have prime_test : (j + a + r.val * N).Coprime q ↔ (j : ZMod q) + (a + r * N) ≠ 0 := by
      rw [Nat.coprime_comm, hq.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, add_assoc]
    simp only [S, Finset.mem_filter, Nat.coprime_mul_iff_right, Nat.coprime_add_mul_right_left,
      prime_test, and_assoc]
  calc
    _ = ∑ r : ZMod q, f (S.filter (fun j : ℕ => (j : ZMod q) + (a + r * N) ≠ 0)).card :=
      Finset.sum_congr rfl (fun r _ => by rw [match_lift])
    _ = _ := sum_over_coprime_lifts N cop a S small f

end Fleet687.LatePrime

#print axioms Fleet687.LatePrime.sum_single_deletion
#print axioms Fleet687.LatePrime.sum_over_coprime_lifts

#print axioms Fleet687.LatePrime.prime_window_lift
