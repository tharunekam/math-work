import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.PolarRadical
import FleetResearch.W23.A401119.PolarDimension
import FleetResearch.W23.A401119.QuadraticTrace
import Mathlib

namespace MathFleet.W23.A401119

theorem simultaneous_binary_one {V : Type*} [AddCommGroup V] (T U : V →+ ZMod 2)
    (a b : V) (ha : T a = 1) (hb : U b = 1) : ∃ x : V, T x = 1 ∧ U x = 1 := by
  have bit (z : ZMod 2) : z = 0 ∨ z = 1 := by fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases bit (T b) with htb | htb
  · rcases bit (U a) with hua | hua
    · exact ⟨a+b, by rw [map_add, ha, htb, add_zero], by rw [map_add, hua, hb, zero_add]⟩
    · exact ⟨a,ha,hua⟩
  · exact ⟨b,htb,hb⟩

theorem binary_trace_frobenius_invariant {m : ℕ} (j : ℕ) (x : GaloisField 2 m) :
    Algebra.trace (ZMod 2) (GaloisField 2 m) (x^(2^j)) =
      Algebra.trace (ZMod 2) (GaloisField 2 m) x := by
  let K := GaloisField 2 m
  let σ := iterateFrobenius K 2 j
  have hs (c : ZMod 2) : σ (algebraMap (ZMod 2) K c) = algebraMap (ZMod 2) K c := by
    have h : c=0 ∨ c=1 := by fin_cases c <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases h with rfl | rfl
    · rw [map_zero,map_zero]
    · rw [map_one,map_one]
  apply (algebraMap (ZMod 2) K).injective
  change algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K (σ x)) = _
  rw [← hs (Algebra.trace (ZMod 2) K x), FiniteField.algebraMap_trace_eq_sum_pow,
    FiniteField.algebraMap_trace_eq_sum_pow, map_sum]
  simp only [map_pow]

noncomputable def polarCoeffLinear (m j : ℕ) :
    GaloisField 2 m →ₗ[ZMod 2] GaloisField 2 m :=
  AddMonoidHom.toZModLinearMap 2 ((iterateFrobenius (GaloisField 2 m) 2 j).toAddMonoidHom +
    (iterateFrobenius (GaloisField 2 m) 2 (m-j)).toAddMonoidHom)

noncomputable def goldPolarTrace (m j : ℕ) :
    GaloisField 2 m →ₗ[ZMod 2] Module.Dual (ZMod 2) (GaloisField 2 m) :=
  LinearMap.comp (Algebra.traceForm (ZMod 2) (GaloisField 2 m)) (polarCoeffLinear m j)

theorem goldPolarTrace_eval {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) (u v : GaloisField 2 m) :
    goldPolarTrace m j u v =
      Algebra.trace (ZMod 2) (GaloisField 2 m) (u^(2^j)*v+v^(2^j)*u) := by
  let T := Algebra.trace (ZMod 2) (GaloisField 2 m)
  change T ((u^(2^j)+u^(2^(m-j)))*v) = _
  rw [add_mul,map_add,map_add]
  congr 1
  have h := binary_trace_frobenius_invariant j (u^(2^(m-j))*v)
  rw [mul_pow,←pow_mul,←pow_add,Nat.sub_add_cancel hj,canonical_pow_full hm] at h
  rw [mul_comm (v^(2^j)) u]
  exact h.symm

theorem goldPolarTrace_radical_dim_le {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    Module.finrank (ZMod 2) (goldPolarTrace m j).ker ≤ m.gcd (j+j) := by
  let K := GaloisField 2 m
  let B := goldPolarTrace m j
  have hin : (B.ker : Set K) ⊆ {u : K | u^(2^j)+u^(2^(m-j))=0} := by
    intro u hu
    let a := u^(2^j)+u^(2^(m-j))
    change a=0
    by_contra ha
    obtain ⟨b,hb⟩ := Algebra.trace_surjective (ZMod 2) K 1
    have hh : B u = 0 := hu
    have hv : Algebra.trace (ZMod 2) K (a*(b/a)) = 0 := DFunLike.congr_fun hh (b/a)
    have he : a*(b/a)=b := (mul_comm a (b/a)).trans (div_mul_cancel₀ b ha)
    rw [he,hb] at hv
    exact one_ne_zero hv
  have hcard := (Set.ncard_le_ncard hin).trans (polar_coefficient_zero_ncard_le hm hj)
  change Nat.card B.ker ≤ 2^m.gcd (j+j) at hcard
  rw [← FiniteField.pow_finrank_eq_natCard 2 B.ker] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

theorem trace_gold_collision_for_nontrivial_root {m j : ℕ} (hm : 0 < m) (hj : j ≤ m)
    (hgap : m.gcd (j+j) + 4 < m) (ζ : GaloisField 2 m) (hz : ζ ≠ 1)
    (hp : ζ^(2^j+1) = 1) :
    let T := Algebra.trace (ZMod 2) (GaloisField 2 m)
    ∃ u v : GaloisField 2 m, u≠v ∧ T u⁻¹=1 ∧ T v⁻¹=1 ∧
      u^(2^j+1)=v^(2^j+1) ∧ T ((u^(2^j+1))⁻¹)=0 := by
  let K := GaloisField 2 m
  let T := Algebra.trace (ZMod 2) K
  let U := Algebra.traceForm (ZMod 2) K ζ
  have hz0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero (2^j))] at hp
    exact zero_ne_one hp
  obtain ⟨b,hb⟩ := Algebra.trace_surjective (ZMod 2) K 1
  have hu : U (b/ζ)=1 := by
    change T (ζ*(b/ζ))=1
    have he : ζ*(b/ζ)=b := (mul_comm ζ (b/ζ)).trans (div_mul_cancel₀ b hz0)
    rw [he]
    exact hb
  obtain ⟨x,hx,hx'⟩ := simultaneous_binary_one T.toAddMonoidHom U.toAddMonoidHom b (b/ζ) hb hu
  have hf : Module.finrank (ZMod 2) K = m := GaloisField.finrank 2 hm.ne'
  obtain ⟨u,hu1,hu2,v,hv1,hv2,hv⟩ :=
    exists_nonzero_polar_on_two_linear_constraints (goldPolarTrace m j) T U (m.gcd (j+j))
      (goldPolarTrace_radical_dim_le hm hj) (by rw [hf]; exact hgap)
  rw [goldPolarTrace_eval hm hj] at hv
  obtain ⟨y,hy,hy',hy0⟩ := trace_quadratic_slice_has_zero j T.toAddMonoidHom T.toAddMonoidHom
    U.toAddMonoidHom x u v hx hx' hu1 hu2 hv1 hv2 hv
  exact trace_reciprocal_gold_collision j T.toAddMonoidHom ζ y hz hp hy hy' hy0

end MathFleet.W23.A401119
