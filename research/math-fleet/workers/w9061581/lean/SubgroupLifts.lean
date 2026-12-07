import UnitLifts
import GroupBounds
import Mathlib.Algebra.BigOperators.Fin

namespace A226014

noncomputable def kernelLiftsEquiv (R p : ℕ) [NeZero R] [NeZero p] (hp : p ∣ R) :
    Fin p ≃ (reduceUnit R p).ker := by
  let f (j : Fin p) : (reduceUnit R p).ker :=
    ⟨liftUnit R p hp 1 j, reduce_lift_unit R p hp 1 j⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have he : unitLiftsEquiv R p hp (1, i) = unitLiftsEquiv R p hp (1, j) :=
      congrArg Subtype.val h
    exact congrArg Prod.snd ((unitLiftsEquiv R p hp).injective he)
  · rintro ⟨z, hz⟩
    obtain ⟨⟨y, j⟩, he⟩ := (unitLiftsEquiv R p hp).surjective z
    change liftUnit R p hp y j = z at he
    have hy : y = 1 := by
      rw [← reduce_lift_unit R p hp y j, he]
      exact hz
    subst y
    exact ⟨j, Subtype.ext he⟩

theorem kernel_card (R p : ℕ) [NeZero R] [NeZero p] (hp : p ∣ R) :
    Nat.card (reduceUnit R p).ker = p := by
  simpa using (Nat.card_congr (kernelLiftsEquiv R p hp)).symm

noncomputable def subgroupLiftsEquiv (R p : ℕ) [NeZero R] [NeZero p] (hp : p ∣ R)
    (H : Subgroup (ZMod (p * R))ˣ) (hker : (reduceUnit R p).ker ≤ H) :
    (H.map (reduceUnit R p) × Fin p) ≃ H := by
  let f (w : H.map (reduceUnit R p) × Fin p) : H :=
    ⟨liftUnit R p hp w.1.val w.2, (lift_membership hp H hker _ _).mpr w.1.property⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨u, i⟩ ⟨v, j⟩ he
    have hv : unitLiftsEquiv R p hp (u.val, i) = unitLiftsEquiv R p hp (v.val, j) :=
      congrArg Subtype.val he
    have hpair := (unitLiftsEquiv R p hp).injective hv
    have hij : i = j := congrArg (fun w : (ZMod R)ˣ × Fin p => w.2) hpair
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) hij
  · rintro ⟨z, hz⟩
    obtain ⟨⟨y, j⟩, he⟩ := (unitLiftsEquiv R p hp).surjective z
    change liftUnit R p hp y j = z at he
    have hy : y ∈ H.map (reduceUnit R p) := (lift_membership hp H hker _ _).mp (by rwa [he])
    exact ⟨(⟨y, hy⟩, j), Subtype.ext he⟩

theorem subgroup_card_lifts (R p : ℕ) [NeZero R] [NeZero p] (hp : p ∣ R)
    (H : Subgroup (ZMod (p * R))ˣ) (hker : (reduceUnit R p).ker ≤ H) :
    Nat.card H = p * Nat.card (H.map (reduceUnit R p)) := by
  simpa [Nat.card_prod, Nat.mul_comm] using (Nat.card_congr (subgroupLiftsEquiv R p hp H hker)).symm

theorem parity_card {α : Type*} [Fintype α] (v : α → ℕ) :
    Nat.card {a : α // v a % 2 = 1} = ∑ a : α, v a % 2 := by
  classical
  calc
    _ = ∑ a : α, if v a % 2 = 1 then 1 else 0 := by
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      split <;> omega

set_option maxHeartbeats 1200000 in
theorem subgroup_parity_lifts (R k : ℕ) [NeZero R] (hp : 2 * k + 1 ∣ R) (hR : R % 2 = 1)
    (H : Subgroup (ZMod ((2 * k + 1) * R))ˣ) (hker : (reduceUnit R (2 * k + 1)).ker ≤ H) :
    Nat.card {w : H // (w.val : ZMod ((2 * k + 1) * R)).val % 2 = 1} =
      k * Nat.card (H.map (reduceUnit R (2 * k + 1))) +
        Nat.card {y : H.map (reduceUnit R (2 * k + 1)) // (y.val : ZMod R).val % 2 = 1} := by
  classical
  let L := H.map (reduceUnit R (2 * k + 1))
  let e := subgroupLiftsEquiv R (2 * k + 1) hp H hker
  let value (w : H) := (w.val : ZMod ((2 * k + 1) * R)).val
  rw [parity_card, parity_card]
  change ∑ w : H, value w % 2 = k * Nat.card L + ∑ y : L, (y.val : ZMod R).val % 2
  rw [← e.sum_comp (fun w : H => value w % 2), Fintype.sum_prod_type]
  have one (y : L) :
      (∑ j : Fin (2 * k + 1), value (e (y, j)) % 2) = k + (y.val : ZMod R).val % 2 := by
    change (∑ j : Fin (2 * k + 1), (liftUnit R (2 * k + 1) hp y.val j :
      ZMod ((2 * k + 1) * R)).val % 2) = _
    simp_rw [lift_unit_val]
    exact (Finset.sum_range (fun j : ℕ => ((y.val : ZMod R).val + j * R) % 2)).symm.trans
      (sum_odd_lifts R _ hR k)
  simp_rw [one]
  rw [Finset.sum_add_distrib]
  have constsum : (∑ _ : L, k) = k * Nat.card L := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    exact Nat.mul_comm _ _
  exact congrArg (fun z : ℕ => z + ∑ y : L, (y.val : ZMod R).val % 2) constsum

end A226014

#print axioms A226014.kernel_card
#print axioms A226014.subgroup_card_lifts
#print axioms A226014.subgroup_parity_lifts
