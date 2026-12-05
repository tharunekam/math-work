prelude
import Init.Data.Nat.Lcm
import ThreeOrbitSizes
import NormalizedOrbitSizes

namespace A154258.ThirdFactor

/-- The number of states attained by steps of size `L` in a cycle of length `T`. -/
def orbitSize (L T : Nat) : Nat := T / Nat.gcd L T

private theorem orbitSize_pos (L T : Nat) (hT : 0 < T) : 0 < orbitSize L T := by
  apply Nat.pos_of_ne_zero
  intro hz
  have h := Nat.div_mul_cancel (Nat.gcd_dvd_right L T)
  change T / Nat.gcd L T = 0 at hz
  rw [hz, Nat.zero_mul] at h
  omega

private theorem lcm_eq_stride_mul (L T : Nat) : Nat.lcm L T = L * orbitSize L T := by
  exact Nat.mul_div_assoc L (Nat.gcd_dvd_right L T)

/-- The least positive period of the walk along a fixed stride is characterized
by a divisibility test for any number of steps. -/
theorem orbitSize_dvd_iff (L T m : Nat) (hL : 0 < L) : orbitSize L T ∣ m ↔ T ∣ L*m := by
  calc
    orbitSize L T ∣ m ↔ L * orbitSize L T ∣ L*m :=
      ⟨Nat.mul_dvd_mul_left L, Nat.dvd_of_mul_dvd_mul_left hL⟩
    _ ↔ T ∣ L*m := by
      rw [← lcm_eq_stride_mul]
      exact Nat.lcm_dvd_mul_self_left_iff_dvd_mul

/-- Preserving a period means replacing the old stride by its lcm with that
period. Normalizing the remaining periods then has exactly the same effect as
normalizing their old orbit sizes by the first orbit size. -/
theorem orbitSize_preserve (L P T : Nat) (hL : 0 < L) (hP : 0 < P) :
    orbitSize (Nat.lcm L P) T = orbitSize (orbitSize L P) (orbitSize L T) := by
  let a := orbitSize L P
  have ha : 0 < a := orbitSize_pos L P hP
  rw [lcm_eq_stride_mul]
  have h (m : Nat) : orbitSize (L*a) T ∣ m ↔ orbitSize a (orbitSize L T) ∣ m := by
    calc
      orbitSize (L*a) T ∣ m ↔ T ∣ (L*a)*m := orbitSize_dvd_iff (L*a) T m (Nat.mul_pos hL ha)
      _ ↔ T ∣ L*(a*m) := by rw [Nat.mul_assoc]
      _ ↔ orbitSize L T ∣ a*m := (orbitSize_dvd_iff L T (a*m) hL).symm
      _ ↔ orbitSize a (orbitSize L T) ∣ m := (orbitSize_dvd_iff a (orbitSize L T) m ha).symm
  exact Nat.dvd_antisymm ((h _).mpr (Nat.dvd_refl _)) ((h _).mp (Nat.dvd_refl _))

private theorem period_dvd_scaled (L T m : Nat) (hm : orbitSize L T ∣ m) : T ∣ L*m := by
  have he : Nat.gcd L T * orbitSize L T = T :=
    (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_right L T))
  have h := Nat.mul_dvd_mul (Nat.gcd_dvd_left L T) hm
  simpa only [he] using h

/-- Start with three exceptional periods and an ordinary stride. A joint union
bound, the two-period union bound after fixing the smallest normalized period,
and the two singleton bounds force all three periods to divide the stride
multiplied by 360. -/
theorem periods_dvd_three_sixty (L P Q R : Nat) (hP : 0 < P) :
    let a := orbitSize L P
    let b := orbitSize L Q
    let c := orbitSize L R
    let u := orbitSize a b
    let v := orbitSize a c
    a ≤ b → b ≤ c → a*b*c ≤ 2*(a*b+a*c+b*c) →
    u*v ≤ 2*(u+v) → orbitSize v u ≤ 2 → orbitSize u v ≤ 2 →
    P ∣ L*360 ∧ Q ∣ L*360 ∧ R ∣ L*360 := by
  intro a b c u v hab hbc hu huv hu₂ hv₂
  have ha : 0 < a := orbitSize_pos L P hP
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hp : Allowed u v ∨ Allowed v u := by
    apply allowed_either_order u v (orbitSize_pos a b hb) (orbitSize_pos a c hc) huv
    · simpa only [orbitSize, Nat.gcd_comm v u] using hu₂
    · exact hv₂
  have hd := three_orbit_sizes_dvd a b c ha hab hbc hu hp
  exact ⟨period_dvd_scaled L P 360 hd.1, period_dvd_scaled L Q 360 hd.2.1,
    period_dvd_scaled L R 360 hd.2.2⟩

end A154258.ThirdFactor

#print axioms A154258.ThirdFactor.orbitSize_dvd_iff
#print axioms A154258.ThirdFactor.orbitSize_preserve
#print axioms A154258.ThirdFactor.periods_dvd_three_sixty
