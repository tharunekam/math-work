module
prelude
public import RationalFloorOrder

@[expose] public section
namespace Erdos41.RationalPowerPerturbation
open RationalPowerOrder RationalFloorOrder

/-- Linear growth of rational powers gives any prescribed floor gap. -/
theorem gap (p q n d : Nat) (hq : 0<q) (hp : q<p)
    (high : (q*q)*d≤n) : term p q n+d≤term p q (n+1) := by
  have large : q*d≤term p q n := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos hq)).mpr
    apply Nat.le_of_mul_le_mul_left (c := q) _ hq
    calc
      q*((q*d)*q^n) = ((q*q)*d)*q^n := by ac_rfl
      _ ≤ (q+n)*q^n := Nat.mul_le_mul_right _ (by omega)
      _ ≤ q*p^n := RationalFloorOrder.linear_growth p q hp n
  have factor : q*(term p q n+d)≤p*term p q n := by
    calc
      _ = q*term p q n+q*d := Nat.mul_add ..
      _ ≤ q*term p q n+term p q n := Nat.add_le_add_left large _
      _ = (q+1)*term p q n := (Nat.succ_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hp
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos hq)).mpr
  calc
    (term p q n+d)*q^(n+1) = (q*(term p q n+d))*q^n := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ (p*term p q n)*q^n := Nat.mul_le_mul_right _ factor
    _ = p*(term p q n*q^n) := Nat.mul_assoc ..
    _ ≤ p*p^n := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
    _ = p^(n+1) := by rw [Nat.pow_succ,Nat.mul_comm]

/-- An arbitrary eventually bounded integer perturbation of rational powers
cannot have any order-(p+q) tail. The threshold and recurrence diameter are
explicit, uniform over the entire perturbation. -/
theorem no_tail (p q B n₀ : Nat) (hq : 0<q) (hp : q<p) (a : Nat → Nat)
    (approx : ∀ n, n₀≤n → a n≤term p q n+B ∧ term p q n≤a n+B)
    (m : Nat) : ¬ BH (p+q) (tail a m) := by
  let t := max n₀ ((q*q)*(2*B+1))
  apply bounded_defect_excludes a p q (p+(p+q)*B) t (by omega)
  · have step : ∀ i, t≤i → a i<a (i+1) := by
      intro i hi
      have h₀ : n₀≤i := Nat.le_trans (Nat.le_max_left ..) hi
      have h₁ := gap p q i (2*B+1) hq hp (Nat.le_trans (Nat.le_max_right ..) hi)
      have e := approx i h₀
      have f := approx (i+1) (by omega)
      omega
    intro i j hi lt
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : i=j
      · subst j; exact step i hi
      · exact Nat.lt_trans (ih (by omega)) (step j (by omega))
  · intro i hi
    have h₀ : n₀≤i := Nat.le_trans (Nat.le_max_left ..) hi
    have e := approx i h₀
    have f := approx (i+1) (by omega)
    have r := recurrence_defect p q i hq hp
    have a₁ := Nat.mul_le_mul_left p e.1
    have a₂ := Nat.mul_le_mul_left p e.2
    have b₁ := Nat.mul_le_mul_left q f.1
    have b₂ := Nat.mul_le_mul_left q f.2
    simp only [Nat.mul_add,Nat.add_mul] at *
    omega

end Erdos41.RationalPowerPerturbation
#print axioms Erdos41.RationalPowerPerturbation.gap
#print axioms Erdos41.RationalPowerPerturbation.no_tail
