import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.CircleExclusion
import FleetResearch.W23.A401119.HalfTrace
import FleetResearch.W23.A401119.Subfield
import Mathlib

namespace MathFleet.W23.A401119

theorem asTraceSum_map {K L : Type*} [Field K] [Field L] [CharP K 2] [CharP L 2]
    (f : K →+* L) (m : ℕ) (x : K) : asTraceSum m (f x)=f (asTraceSum m x) := by
  simp only [asTraceSum,map_sum,map_pow]

theorem power_of_two_frobenius_slope_excluded {m s j t : ℕ}
    (hm : 10 ≤ m) (hms : m=2^s) (hj : 0 < j) (hjm : j < m) (ht : 0 < t)
    (hs : Nat.ModEq (2^m+1) (2*t+1) (2^j)) :
    4 < OMA.S_oeis_a401119.diffUnif (m+m) (minusNihoExponent m t) := by
  let K := GaloisField 2 m
  let L := GaloisField 2 (m+m)
  let T := Algebra.trace (ZMod 2) K
  obtain ⟨f⟩ := galoisField_subfield_embeds (t:=m) (n:=m+m)
    (by omega) (by omega) (show m ∣ m+m from dvd_add (dvd_refl m) (dvd_refl m))
  obtain ⟨u,v,hne,hu,hv,he,hb⟩ := trace_gold_collision_on_power_of_two hm hms hj hjm
  have hnz (y : K) (hy : T y⁻¹=1) : y≠0 := by
    rintro rfl
    rw [inv_zero,map_zero] at hy
    exact zero_ne_one hy
  have hfixed (y : K) : (f y)^(2^m)=f y := by rw [←map_pow,canonical_pow_full (by omega)]
  have htrace (y : K) : asTraceSum m (f y)⁻¹ = f (algebraMap (ZMod 2) K (T y⁻¹)) := by
    rw [←map_inv₀,asTraceSum_map f.toRingHom,←algebraMap_trace_eq_asTraceSum (by omega)]
    rfl
  apply two_trace_circle_and_base_exclude (m:=m) (t:=t) (j:=j) (by omega) ht hs (f u) (f v)
    (fun h => hnz u hu (f.injective (h.trans (map_zero f).symm)))
    (fun h => hnz v hv (f.injective (h.trans (map_zero f).symm)))
    (fun h => hne (f.injective h)) (hfixed u) (hfixed v)
  · rw [htrace,hu,map_one,map_one]
  · rw [htrace,hv,map_one,map_one]
  · simpa only [map_pow] using congrArg f he
  · rw [←map_pow,htrace,hb,map_zero,map_zero]

end MathFleet.W23.A401119
