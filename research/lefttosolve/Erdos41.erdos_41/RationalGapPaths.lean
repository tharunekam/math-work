module
prelude
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Dvd
public import Init.Grind
import Init.ByCases

@[expose] public section
namespace Erdos41.RationalGapPaths

private theorem powers {r s L : Nat} {u : Nat → Nat}
    (step : ∀ i, i < L → r*u (i+1) = s*u i) (k : Nat) (bound : k ≤ L) :
    r^k*u k = s^k*u 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      r^(k+1)*u (k+1) = r^k*(r*u (k+1)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ = r^k*(s*u k) := by rw [step k (by omega)]
      _ = s*(r^k*u k) := Nat.mul_left_comm _ _ _
      _ = s*(s^k*u 0) := by rw [ih (by omega)]
      _ = s^(k+1)*u 0 := by rw [Nat.pow_succ, Nat.mul_comm (s^k) s, Nat.mul_assoc]

/-- A length-L rational chain forces denominator-power divisibility at
its initial site and numerator-power divisibility at its terminal site. -/
theorem endpoints {r s L : Nat} {u : Nat → Nat} (coprime : Nat.gcd r s = 1)
    (step : ∀ i, i < L → r*u (i+1) = s*u i) : r^L ∣ u 0 ∧ s^L ∣ u L := by
  have eqv := powers step L (Nat.le_refl L)
  have h0 : r^L ∣ s^L * u 0 := ⟨u L, eqv.symm⟩
  have hL : s^L ∣ r^L * u L := ⟨u 0, eqv⟩
  have g : Nat.gcd (r^L) (s^L) = 1 := Nat.pow_gcd_pow_of_gcd_eq_one coprime
  have g' : Nat.gcd (s^L) (r^L) = 1 := by rwa [Nat.gcd_comm]
  have h0' := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h0
  have hL' := Nat.dvd_gcd_mul_iff_dvd_mul.mpr hL
  simpa only [g, g', Nat.one_mul] using And.intro h0' hL'

/-- Endpoint certificate in the original signed affine coordinates. -/
theorem affine_endpoints {r s L : Nat} {t : Int} {a : Nat → Int}
    (coprime : Nat.gcd r s = 1)
    (step : ∀ i, i < L → (r:Int)*a (i+1) = (s:Int)*a i+t) :
    r^L ∣ (((s:Int)-r)*a 0+t).natAbs ∧ s^L ∣ (((s:Int)-r)*a L+t).natAbs := by
  apply endpoints (u := fun i => (((s:Int)-r)*a i+t).natAbs) coprime
  intro i hi
  have eqv : (r:Int)*(((s:Int)-r)*a (i+1)+t) =
      (s:Int)*(((s:Int)-r)*a i+t) := by
    calc
      _ = ((s:Int)-r)*((r:Int)*a (i+1)) + (r:Int)*t := by grind only
      _ = _ := by rw [step i hi]; grind only
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs eqv

private theorem index_lt_pow {r : Nat} (large : 2 ≤ r) (n : Nat) : n < r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have grow := Nat.mul_le_mul_left (r^n) large
    rw [Nat.pow_succ]
    omega

/-- Every infinite integer path for a reduced nonintegral rational
affine map starts at the fixed point. -/
theorem infinite_starts_fixed {r s : Nat} {t : Int} {a : Nat → Int}
    (coprime : Nat.gcd r s = 1) (large : 2 ≤ r)
    (step : ∀ i, (r:Int)*a (i+1) = (s:Int)*a i+t) :
    ((s:Int)-r)*a 0+t = 0 := by
  let z := ((s:Int)-r)*a 0+t
  by_cases hz : z = 0
  · exact hz
  · have pos := Int.natAbs_pos.mpr hz
    have hd := (affine_endpoints (L := z.natAbs) coprime (fun i _ => step i)).1
    have cap := Nat.le_of_dvd pos hd
    have lt := index_lt_pow large z.natAbs
    omega

end Erdos41.RationalGapPaths

#print axioms Erdos41.RationalGapPaths.endpoints
#print axioms Erdos41.RationalGapPaths.affine_endpoints
#print axioms Erdos41.RationalGapPaths.infinite_starts_fixed
