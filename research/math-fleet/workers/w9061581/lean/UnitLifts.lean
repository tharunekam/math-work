import RadicalLifts
import Mathlib.Data.ZMod.Basic

namespace A226014

theorem lifted_coprime (R p y j : ℕ) (hp : p ∣ R) :
    (y + j * R).Coprime (p * R) ↔ y.Coprime R := by
  constructor
  · intro h
    have hh := Nat.Coprime.of_dvd_right (dvd_mul_left R p) h
    simpa using hh
  · intro h
    have hr : (y + j * R).Coprime R := by simpa using h
    exact Nat.Coprime.mul_right (Nat.Coprime.of_dvd_right hp hr) hr

def reduceUnit (R p : ℕ) : (ZMod (p * R))ˣ →* (ZMod R)ˣ :=
  Units.map (ZMod.castHom (dvd_mul_left R p) (ZMod R)).toMonoidHom

def liftUnit (R p : ℕ) (hp : p ∣ R) (y : (ZMod R)ˣ) (j : Fin p) :
    (ZMod (p * R))ˣ :=
  ZMod.unitOfCoprime ((y : ZMod R).val + j.val * R)
    ((lifted_coprime R p _ _ hp).mpr (ZMod.val_coe_unit_coprime y))

theorem lift_unit_val (R p : ℕ) [NeZero R] (hp : p ∣ R) (y : (ZMod R)ˣ) (j : Fin p) :
    (liftUnit R p hp y j : ZMod (p * R)).val = (y : ZMod R).val + j.val * R := by
  rw [liftUnit, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt]
  calc
    (y : ZMod R).val + j.val * R < R + j.val * R := Nat.add_lt_add_right (ZMod.val_lt _) _
    _ = (j.val + 1) * R := by rw [Nat.add_mul, one_mul, Nat.add_comm]
    _ ≤ p * R := Nat.mul_le_mul_right R j.isLt

theorem reduce_lift_unit (R p : ℕ) [NeZero R] (hp : p ∣ R) (y : (ZMod R)ˣ) (j : Fin p) :
    reduceUnit R p (liftUnit R p hp y j) = y := by
  apply Units.ext
  change (ZMod.castHom (dvd_mul_left R p) (ZMod R))
    ((liftUnit R p hp y j : (ZMod (p * R))ˣ) : ZMod (p * R)) = (y : ZMod R)
  rw [liftUnit, ZMod.coe_unitOfCoprime, map_natCast]
  simp

def lowerUnit (R p : ℕ) (z : (ZMod (p * R))ˣ) : (ZMod R)ˣ :=
  ZMod.unitOfCoprime ((z : ZMod (p * R)).val % R)
    ((ZMod.coprime_mod_iff_coprime _ _).mpr
      (Nat.Coprime.of_dvd_right (dvd_mul_left R p) (ZMod.val_coe_unit_coprime z)))

def liftIndex (R p : ℕ) [NeZero R] [NeZero p] (z : (ZMod (p * R))ˣ) : Fin p :=
  ⟨(z : ZMod (p * R)).val / R, (Nat.div_lt_iff_lt_mul
    (Nat.pos_of_ne_zero (NeZero.ne R))).mpr (ZMod.val_lt _)⟩

/-- Every unit modulo pR is uniquely y+jR when p divides R. -/
noncomputable def unitLiftsEquiv (R p : ℕ) [NeZero R] [NeZero p] (hp : p ∣ R) :
    ((ZMod R)ˣ × Fin p) ≃ (ZMod (p * R))ˣ where
  toFun := fun w => liftUnit R p hp w.1 w.2
  invFun := fun z => (lowerUnit R p z, liftIndex R p z)
  left_inv := by
    rintro ⟨y, j⟩
    apply Prod.ext
    · apply Units.ext
      change ((lowerUnit R p (liftUnit R p hp y j) : (ZMod R)ˣ) : ZMod R) = (y : ZMod R)
      rw [lowerUnit, ZMod.coe_unitOfCoprime, lift_unit_val, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (ZMod.val_lt _)]
      simp
    · apply Fin.ext
      change (liftUnit R p hp y j : ZMod (p * R)).val / R = j.val
      rw [lift_unit_val, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero (NeZero.ne R)),
        Nat.div_eq_of_lt (ZMod.val_lt _), Nat.zero_add]
  right_inv := by
    intro z
    apply Units.ext
    apply ZMod.val_injective
    change (liftUnit R p hp (lowerUnit R p z) (liftIndex R p z) : ZMod (p * R)).val = _
    rw [lift_unit_val, lowerUnit, ZMod.coe_unitOfCoprime,
      ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne R)))]
    change (z : ZMod (p * R)).val % R + ((z : ZMod (p * R)).val / R) * R = _
    simpa only [Nat.mul_comm] using Nat.mod_add_div (z : ZMod (p * R)).val R

theorem lift_membership {R p : ℕ} [NeZero R] (hp : p ∣ R)
    (H : Subgroup (ZMod (p * R))ˣ) (hker : (reduceUnit R p).ker ≤ H)
    (y : (ZMod R)ˣ) (j : Fin p) :
    liftUnit R p hp y j ∈ H ↔ y ∈ H.map (reduceUnit R p) := by
  rw [← full_lifts_of_kernel _ H hker, reduce_lift_unit]

end A226014

#print axioms A226014.unitLiftsEquiv
#print axioms A226014.lift_membership
