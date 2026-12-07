import UnitLifts

namespace A226014.Support

theorem lifted_coprime (R p y j : ℕ) (hp : ∀ z : ℕ, z.Coprime R → z.Coprime p) :
    (y + j * R).Coprime (p * R) ↔ y.Coprime R := by
  constructor
  · intro h
    have hh := Nat.Coprime.of_dvd_right (dvd_mul_left R p) h
    simpa using hh
  · intro h
    have hr : (y + j * R).Coprime R := by simpa using h
    exact Nat.Coprime.mul_right (hp _ hr) hr

def liftUnit (R p : ℕ) (hp : ∀ z : ℕ, z.Coprime R → z.Coprime p) (y : (ZMod R)ˣ) (j : Fin p) :
    (ZMod (p * R))ˣ :=
  ZMod.unitOfCoprime ((y : ZMod R).val + j.val * R)
    ((lifted_coprime R p _ _ hp).mpr (ZMod.val_coe_unit_coprime y))

theorem lift_unit_val (R p : ℕ) [NeZero R] (hp : ∀ z : ℕ, z.Coprime R → z.Coprime p) (y : (ZMod R)ˣ) (j : Fin p) :
    (liftUnit R p hp y j : ZMod (p * R)).val = (y : ZMod R).val + j.val * R := by
  rw [liftUnit, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt]
  calc
    (y : ZMod R).val + j.val * R < R + j.val * R := Nat.add_lt_add_right (ZMod.val_lt _) _
    _ = (j.val + 1) * R := by rw [Nat.add_mul, one_mul, Nat.add_comm]
    _ ≤ p * R := Nat.mul_le_mul_right R j.isLt

theorem reduce_lift_unit (R p : ℕ) [NeZero R] (hp : ∀ z : ℕ, z.Coprime R → z.Coprime p) (y : (ZMod R)ˣ) (j : Fin p) :
    reduceUnit R p (liftUnit R p hp y j) = y := by
  apply Units.ext
  change (ZMod.castHom (dvd_mul_left R p) (ZMod R))
    ((liftUnit R p hp y j : (ZMod (p * R))ˣ) : ZMod (p * R)) = (y : ZMod R)
  rw [liftUnit, ZMod.coe_unitOfCoprime, map_natCast]
  simp

/-- Every unit modulo pR has a unique lift coordinate when each prime factor of p divides R. -/
noncomputable def unitLiftsEquiv (R p : ℕ) [NeZero R] [NeZero p] (hp : ∀ z : ℕ, z.Coprime R → z.Coprime p) :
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

theorem lift_membership {R p : ℕ} [NeZero R] (hp : ∀ z : ℕ, z.Coprime R → z.Coprime p)
    (H : Subgroup (ZMod (p * R))ˣ) (hker : (reduceUnit R p).ker ≤ H)
    (y : (ZMod R)ˣ) (j : Fin p) :
    liftUnit R p hp y j ∈ H ↔ y ∈ H.map (reduceUnit R p) := by
  rw [← full_lifts_of_kernel _ H hker, reduce_lift_unit]

theorem prime_power_support (p a b : ℕ) (ha : 0 < a) :
    ∀ z : ℕ, z.Coprime (p^a) → z.Coprime (p^b) := by
  intro z hz
  have hd : p ∣ p^a := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = k+1 := ⟨a-1, by omega⟩
    rw [pow_succ]
    exact dvd_mul_left p (p^k)
  exact (Nat.Coprime.of_dvd_right hd hz).pow_right b

end A226014.Support
#print axioms A226014.Support.prime_power_support
