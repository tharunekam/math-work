import OriginalCyclicGridBasics

namespace E138Regularity.Higher
open Finset

private theorem grid_power_loss (a r n : ℕ) :
    (a+r)^(n+1) ≤ a^(n+1)+(n+1)*r*(a+r)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have compare := Nat.mul_le_mul_right r
      (Nat.pow_le_pow_left (show a ≤ a+r by omega) (n+1))
    calc
      (a+r)^(n+1+1) = (a+r)^(n+1)*(a+r) := pow_succ _ _
      _ ≤ (a^(n+1)+(n+1)*r*(a+r)^n)*(a+r) := Nat.mul_le_mul_right _ ih
      _ = a^(n+2)+a^(n+1)*r+(n+1)*r*(a+r)^(n+1) := by
        rw [pow_succ a (n+1), pow_succ (a+r) n]
        ring
      _ ≤ a^(n+2)+(a+r)^(n+1)*r+(n+1)*r*(a+r)^(n+1) := by omega
      _ = a^(n+2)+(n+2)*r*(a+r)^(n+1) := by ring

/-- Uniform torus grid cells cost at most one remainder strip in each
original direction, measured in absolute fractions of original sites. -/
theorem original_torus_grid_loss (p K n : ℕ) (positive : 0 < K) :
    p^(n+1)-((p/K)*K)^(n+1) ≤ (n+1)*K*p^n := by
  have de : (p/K)*K+p%K = p := by
    simpa only [Nat.mul_comm (p/K)] using Nat.div_add_mod p K
  have base := grid_power_loss ((p/K)*K) (p%K) n
  rw [de] at base
  have rem := Nat.mul_le_mul_right (p^n)
    (Nat.mul_le_mul_left (n+1) (Nat.mod_lt p positive).le)
  omega

/-- The ordinary q-grid of boxes is disjoint in *all* original
frequency directions, with a common genuine nonzero physical step. -/
theorem original_torus_grid_injective {p K n : ℕ} [Fact p.Prime]
    (base : Fin n → ZMod p) (q : ZMod p) (nz : q ≠ 0) :
    Function.Injective (fun z : (Fin n → Fin (p/K)) × (Fin n → Fin K) =>
      fun i => base i+q*((z.1 i).val*K+(z.2 i).val : ℕ)) := by
  intro u v same
  have both (i : Fin n) : (u.1 i, u.2 i) = (v.1 i, v.2 i) :=
    original_grid_index_injective (K := K) (base i) q nz (congrFun same i)
  exact Prod.ext (funext (fun i => congrArg Prod.fst (both i)))
    (funext (fun i => congrArg Prod.snd (both i)))

/-- Count the *actual uncovered original tuples*, including all final
remainders, for the small-step grid in arbitrary dimension. -/
theorem actual_torus_exception_count {p K n : ℕ} [Fact p.Prime]
    (base : Fin (n+1) → ZMod p) (q : ZMod p) (nz : q ≠ 0) (positive : 0 < K) :
    let index := fun z : (Fin (n+1) → Fin (p/K)) × (Fin (n+1) → Fin K) =>
      fun i => base i+q*((z.1 i).val*K+(z.2 i).val : ℕ)
    (univ \ univ.image index).card ≤ (n+1)*K*p^n := by
  classical
  intro index
  have inject : Function.Injective index := original_torus_grid_injective base q nz
  rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ inject]
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_prod, ← Nat.mul_pow]
  exact original_torus_grid_loss p K n positive

end E138Regularity.Higher
