import UnitLiftsSupport
import SubgroupLifts
import Mathlib.Algebra.BigOperators.Fin

namespace A226014.Support

noncomputable def kernelLiftsEquiv (R p : ℕ) [NeZero R] [NeZero p] (hp : ∀ z : ℕ, z.Coprime R → z.Coprime p) :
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

theorem kernel_card (R p : ℕ) [NeZero R] [NeZero p] (hp : ∀ z : ℕ, z.Coprime R → z.Coprime p) :
    Nat.card (reduceUnit R p).ker = p := by
  simpa using (Nat.card_congr (kernelLiftsEquiv R p hp)).symm

noncomputable def subgroupLiftsEquiv (R p : ℕ) [NeZero R] [NeZero p] (hp : ∀ z : ℕ, z.Coprime R → z.Coprime p)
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

theorem subgroup_card_lifts (R p : ℕ) [NeZero R] [NeZero p] (hp : ∀ z : ℕ, z.Coprime R → z.Coprime p)
    (H : Subgroup (ZMod (p * R))ˣ) (hker : (reduceUnit R p).ker ≤ H) :
    Nat.card H = p * Nat.card (H.map (reduceUnit R p)) := by
  simpa [Nat.card_prod, Nat.mul_comm] using (Nat.card_congr (subgroupLiftsEquiv R p hp H hker)).symm

set_option maxHeartbeats 1200000 in
theorem subgroup_parity_lifts (R k : ℕ) [NeZero R] (hp : ∀ z : ℕ, z.Coprime R → z.Coprime (2 * k + 1)) (hR : R % 2 = 1)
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

theorem kernel_le_of_full_card (R m : ℕ) [NeZero R] [NeZero m]
    (hS : ∀ z : ℕ, z.Coprime R → z.Coprime m)
    (H : Subgroup (ZMod (m * R))ˣ)
    (hc : Nat.card H = m * Nat.card (H.map (reduceUnit R m))) :
    (reduceUnit R m).ker ≤ H := by
  classical
  let f := reduceUnit R m
  let K := (H.map f).comap f
  have hle : H ≤ K := by intro z hz; exact ⟨z,hz,rfl⟩
  have hk : f.ker ≤ K := by
    intro z hz
    change f z ∈ H.map f
    change f z = 1 at hz
    rw [hz]
    exact (H.map f).one_mem
  have him : K.map f = H.map f := by
    apply le_antisymm
    · rintro z ⟨y,hy,rfl⟩
      exact hy
    · exact Subgroup.map_mono hle
  have hkcard := subgroup_card_lifts R m hS K hk
  change Nat.card K = m * Nat.card (K.map f) at hkcard
  rw [him] at hkcard
  have he : H = K := Subgroup.eq_of_le_of_card_ge hle (le_of_eq (hkcard.trans hc.symm))
  rw [he]
  exact hk

end A226014.Support
#print axioms A226014.Support.kernel_le_of_full_card
