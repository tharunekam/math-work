module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Dvd
import Init.Omega

public section
namespace Residual2657Symbolic

private theorem powMod_eq (v b : Nat) : ∀ (f e : Nat), e < 16 ^ f →
    @Nat.rec (fun _ => Nat → Nat) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f e = b ^ e % v
  | 0, e, h => by
    have he : e = 0 := by rw [Nat.pow_zero] at h; omega
    rw [he, Nat.pow_zero]
    rfl
  | f + 1, e, h => by
    have hlt : e / 16 < 16 ^ f := by rw [Nat.pow_succ] at h; omega
    change (@Nat.rec (fun _ => Nat → Nat) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f (e / 16)) ^ 16 * b ^ (e % 16) % v = b ^ e % v
    rw [powMod_eq v b f (e / 16) hlt]
    conv => rhs; rw [← Nat.div_add_mod e 16, Nat.pow_add, Nat.pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem dvd_pow_add_one_of_powMod (b e q f : Nat) (he : e < 16 ^ f) (hq : 1 ≤ q)
    (hmod : @Nat.rec (fun _ => Nat → Nat) (fun _ => 1 % q)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % q) f e = q - 1) :
    q ∣ b ^ e + 1 := by
  rw [powMod_eq q b f e he] at hmod
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
  cases Nat.eq_or_lt_of_le hq with
  | inl h => subst q; rfl
  | inr hgt => rw [Nat.mod_eq_of_lt hgt, Nat.sub_add_cancel hq, Nat.mod_self]


private theorem viaMod {m d F : Nat}
    (closure : ∀ d F : Nat, F ∣ 4 ^ d + 1 → F % 3 = 2 → Nat.Coprime F (2 * 5 * 23 * 41 * 53 * 97) → ¬ d ∣ m)
    (he : d < 16 ^ 6) (hF : 1 ≤ F)
    (hmod : @Nat.rec (fun _ => Nat → Nat) (fun _ => 1 % F)
      (fun _ ih n => (ih (n / 16)) ^ 16 * 4 ^ (n % 16) % F) 6 d = F - 1)
    (shr : F % 3 = 2) (cop : Nat.Coprime F (2 * 5 * 23 * 41 * 53 * 97)) :
    ¬ d ∣ m :=
  closure d F (dvd_pow_add_one_of_powMod 4 d F 6 he hF hmod) shr cop

theorem square_test {m : Nat}
    (all : ∀ d F : Nat, F ∣ 4 ^ d + 1 → F % 3 = 2 →
      Nat.Coprime F (2 * 5 * 23 * 41 * 53 * 97) → ¬ d ∣ m) :
    ¬ 2657 ^ 2 ∣ m :=
  viaMod (d := 2657 ^ 2) (F := 28238597) all
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

theorem mixed_test {m : Nat}
    (all : ∀ d F : Nat, F ∣ 4 ^ d + 1 → F % 3 = 2 →
      Nat.Coprime F (2 * 5 * 23 * 41 * 53 * 97) → ¬ d ∣ m) :
    ¬ 2657 * 3761 ∣ m :=
  viaMod (d := 2657 * 3761) (F := 365782930109) all
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

#print axioms square_test
#print axioms mixed_test

end Residual2657Symbolic
