import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.AbsoluteArtinSchreier
import FleetResearch.W23.A401119.PolarSynthesis
import FleetResearch.W23.A401119.FermatSlope
import Mathlib

namespace MathFleet.W23.A401119

theorem half_index_gold_trace_zero {j : ℕ} (hj : 0 < j) (y : GaloisField 2 (j+j)) :
    Algebra.trace (ZMod 2) (GaloisField 2 (j+j)) (y^(2^j+1))=0 := by
  have hm : 0 < j+j := by omega
  have hfix : (y^(2^j+1))^(2^j)=y^(2^j+1) := by
    rw [pow_succ y (2^j),mul_pow,←pow_mul,←pow_add,canonical_pow_full hm,mul_comm]
  apply (algebraMap (ZMod 2) (GaloisField 2 (j+j))).injective
  rw [map_zero,algebraMap_trace_eq_asTraceSum hm.ne',asTraceSum_double_of_fixed hfix]

theorem half_index_trace_collision {j : ℕ} (hj : 0 < j) (ζ : GaloisField 2 (j+j))
    (hz : ζ≠1) (hp : ζ^(2^j+1)=1) :
    let T:=Algebra.trace (ZMod 2) (GaloisField 2 (j+j))
    ∃ u v : GaloisField 2 (j+j), u≠v ∧ T u⁻¹=1 ∧ T v⁻¹=1 ∧
      u^(2^j+1)=v^(2^j+1) ∧ T ((u^(2^j+1))⁻¹)=0 := by
  let K := GaloisField 2 (j+j)
  let T := Algebra.trace (ZMod 2) K
  let U := Algebra.traceForm (ZMod 2) K ζ
  have hz0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : 2^j+1 ≠ 0)] at hp
    exact zero_ne_one hp
  obtain ⟨b,hb⟩ := Algebra.trace_surjective (ZMod 2) K 1
  have hu : U (b/ζ)=1 := by
    change T (ζ*(b/ζ))=1
    have he : ζ*(b/ζ)=b := by field_simp
    rw [he]
    exact hb
  obtain ⟨y,hy,hy'⟩ := simultaneous_binary_one T.toAddMonoidHom U.toAddMonoidHom b (b/ζ) hb hu
  exact trace_reciprocal_gold_collision j T.toAddMonoidHom ζ y hz hp hy hy'
    (half_index_gold_trace_zero hj y)

theorem trace_gold_collision_on_power_of_two {m s j : ℕ} (hm : 10 ≤ m) (hms : m=2^s)
    (hj : 0 < j) (hjm : j < m) :
    let T:=Algebra.trace (ZMod 2) (GaloisField 2 m)
    ∃ u v : GaloisField 2 m, u≠v ∧ T u⁻¹=1 ∧ T v⁻¹=1 ∧
      u^(2^j+1)=v^(2^j+1) ∧ T ((u^(2^j+1))⁻¹)=0 := by
  obtain ⟨g,hg,hg1,hg2⟩ := root_divisor_for_power_of_two_dimension s j 2
    (by decide) hj (hms ▸ hjm)
  rw [← hms] at hg2
  obtain ⟨ζ,hζ,hp⟩ := exists_nontrivial_unity_of_common_divisor (m:=m) (k:=2^j+1)
    (by omega) hg hg1 hg2
  by_cases hmid : j+j=m
  · subst m
    exact half_index_trace_collision hj ζ hζ hp
  · exact trace_gold_collision_for_nontrivial_root (by omega) (by omega)
      (gcd_gap_away_from_middle hm hj hjm hmid) ζ hζ hp

end MathFleet.W23.A401119
