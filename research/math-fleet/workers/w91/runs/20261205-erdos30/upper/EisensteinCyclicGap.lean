import EisensteinCarryGap
import Mathlib.GroupTheory.Index

namespace W91.EisensteinCarry

theorem balanced_of_surjective {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (π : G →+ ZMod 3) (hπ : Function.Surjective π) :
    3 * (zeroFiber π).card = Fintype.card G := by
  let e : ↥(zeroFiber π) ≃ π.ker :=
    { toFun := fun a => ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
      invFun := fun a => ⟨a.1, by
        simpa [zeroFiber] using (show π a.1 = 0 from a.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : (zeroFiber π).card = Nat.card π.ker := by
    calc
      _ = Nat.card ↥(zeroFiber π) := by simp [Nat.card_eq_fintype_card]
      _ = Nat.card π.ker := Nat.card_congr e
  have h : Nat.card π.ker * Nat.card (ZMod 3) = Nat.card G := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ).toEquiv]
    exact π.ker.card_mul_index
  rw [← he] at h
  simpa [Nat.card_eq_fintype_card, ZMod.card, Nat.mul_comm] using h

/-- The quotient of the actual cyclic group is the canonical reduction mod three. -/
def modThree {m : ℕ} (h : 3 ∣ m) : ZMod m →+ ZMod 3 :=
  (ZMod.castHom h (ZMod 3)).toAddMonoidHom

theorem cyclic_natural_modulus {m : ℕ} [NeZero m] (h : 3 ∣ m)
    (A : Finset (ZMod m))
    (hm : (m : ℤ) = (A.card : ℤ) * ((A.card : ℤ) - 1) + 1) :
    4 * |residueNorm A (coloring (modThree h)) - ((A.card : ℤ) - 1)| ≤
      3 * ∑ d, |deficit A d| := by
  apply natural_modulus_defect A (modThree h)
  · simpa only [ZMod.card] using hm
  · exact_mod_cast balanced_of_surjective (modThree h) (ZMod.castHom_surjective h)

/-- The concrete cyclic conclusion has just the rank hypothesis. -/
theorem rank86_cyclic (A : Finset (ZMod 7311)) (hk : A.card = 86) :
    8 ≤ ∑ d, |deficit A d| := by
  let π := modThree (m := 7311) (by decide)
  have hp : Function.Surjective π := ZMod.castHom_surjective (by decide : 3 ∣ 7311)
  have hb := balanced_of_surjective π hp
  rw [ZMod.card] at hb
  exact rank86_defect A π hk (ZMod.card _) (by omega)

end W91.EisensteinCarry
