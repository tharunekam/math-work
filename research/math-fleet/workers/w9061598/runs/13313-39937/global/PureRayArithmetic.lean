prelude
import Init.Omega
import Init.Data.Nat.Lemmas

/-! Arithmetic for the rational-remainder proof on a pure supplier ray.
The inclusive right endpoint handles a dyadic expansion with an all-ones tail. -/
namespace E1052PureRay

theorem twice_le_power_mul {u v r : Nat} (h : u < v) :
    2*(2^u*r) ≤ 2^v*r := by
  have hp : 2^(u+1) ≤ 2^v := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have hm := Nat.mul_le_mul_right r hp
  simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm

theorem same_gap {B r u v : Nat}
    (hu : B < 2^u*r) (hu' : 2^u*r ≤ 2*B)
    (hv : B < 2^v*r) (hv' : 2^v*r ≤ 2*B) : u=v := by
  apply Nat.le_antisymm
  · by_contra bad
    have h : v<u := by omega
    have hn := twice_le_power_mul (r:=r) h
    omega
  · by_contra bad
    have h : u<v := by omega
    have hn := twice_le_power_mul (r:=r) h
    omega

theorem deterministic_step {B r t u v : Nat} (h₁ : 0 < r) (h₂ : r ≤ B)
    (h₃ : 0 < t) (h₄ : t ≤ B) {w : Nat}
    (h₅ : 2^u*w = B+r) (h₆ : 2^v*w = B+t) : u=v ∧ r=t := by
  have hv : u=v := same_gap (B:=B) (r:=w) (by omega) (by omega) (by omega) (by omega)
  subst v
  exact ⟨rfl, by omega⟩

theorem repeated_remainders {B : Nat} (r v : Nat → Nat)
    (positive : ∀ i, 0 < r i) (bound : ∀ i, r i ≤ B)
    (step : ∀ i, 2^(v i)*r i = B+r (i+1))
    {i j : Nat} (eqn : r i = r j) :
    ∀ k, r (i+k) = r (j+k) ∧ v (i+k) = v (j+k) := by
  have next : ∀ a b, r a = r b → v a=v b ∧ r (a+1)=r (b+1) := by
    intro a b h
    apply deterministic_step (B:=B) (w:=r b)
      (positive _) (bound _) (positive _) (bound _)
    · simpa only [h] using step a
    · exact step b
  intro k
  induction k with
  | zero => exact ⟨eqn,(next _ _ eqn).1⟩
  | succ k ih =>
    have h := (next _ _ ih.1).2
    exact ⟨h,(next _ _ h).1⟩

#print axioms twice_le_power_mul
#print axioms same_gap
#print axioms deterministic_step
#print axioms repeated_remainders
end E1052PureRay
