import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.KloMoment
import Mathlib

/-! Trivial and nontrivial Fourier modes of the actual absolute trace sign.
The fourth-moment estimate is sufficient in degrees at least nine. -/
namespace MathFleet.W23.A401119
open scoped BigOperators

theorem klo_character_orthogonality {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {χ : K → ℤ} (h0 : χ 0=1) (ha : ∀ x y, χ (x+y)=χ x*χ y)
    (hn : ∃ u, χ u = -1) (t : K) :
    (∑ a : K, χ (a*t))=if t=0 then (Fintype.card K : ℤ) else 0 := by
  by_cases ht : t=0
  · subst t
    simp [h0]
  rw [if_neg ht]
  obtain ⟨u,hu⟩ := hn
  have hh : (∑ a : K, χ (a*t)) = -∑ a : K, χ (a*t) := by
    calc
      _=∑ a : K, χ ((a+u/t)*t) := ((Equiv.addRight (u/t)).sum_comp (fun a : K => χ (a*t))).symm
      _=∑ a : K, -χ (a*t) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [add_mul,div_mul_cancel₀ u ht,ha,hu]
        ring
      _=_ := Finset.sum_neg_distrib
  omega

noncomputable def kloTraceSign (m : ℕ) (x : GaloisField 2 m) : ℤ :=
  if Algebra.trace (ZMod 2) (GaloisField 2 m) x=0 then 1 else -1

theorem klo_trace_sign_zero (m : ℕ) : kloTraceSign m 0=1 := by
  simp [kloTraceSign]

theorem klo_trace_sign_add (m : ℕ) (x y : GaloisField 2 m) :
    kloTraceSign m (x+y)=kloTraceSign m x*kloTraceSign m y := by
  unfold kloTraceSign
  rw [map_add]
  generalize Algebra.trace (ZMod 2) (GaloisField 2 m) x=a
  generalize Algebra.trace (ZMod 2) (GaloisField 2 m) y=b
  fin_cases a <;> fin_cases b <;> decide

theorem klo_trace_sign_nontrivial (m : ℕ) : ∃ u, kloTraceSign m u = -1 := by
  obtain ⟨u,hu⟩ := Algebra.trace_surjective (ZMod 2) (GaloisField 2 m) 1
  exact ⟨u,by simp [kloTraceSign,hu]⟩

theorem klo_trace_sign_orthogonal (m : ℕ) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] (t : GaloisField 2 m) :
    (∑ a : GaloisField 2 m, kloTraceSign m (a*t)) =
      if t=0 then (Fintype.card (GaloisField 2 m) : ℤ) else 0 :=
  klo_character_orthogonality (klo_trace_sign_zero m) (klo_trace_sign_add m) (klo_trace_sign_nontrivial m) t

theorem klo_integer_four_bound {q k : ℤ} (hq : 512≤q)
    (hk : k^4 ≤ q*(2*q^2-2*q-3)) : -q ≤ 4*k ∧ 4*k ≤ q := by
  have hq0 : 0 ≤ q := by omega
  have hpow : (4*k)^4 ≤ q^4 := by
    calc
      _=256*k^4 := by ring
      _≤256*(q*(2*q^2-2*q-3)) := by linarith
      _≤512*q^3 := by nlinarith [sq_nonneg q]
      _≤q*q^3 := mul_le_mul_of_nonneg_right hq (pow_nonneg hq0 3)
      _=q^4 := by ring
  constructor
  · by_contra! hh
    have hh' : q < -(4*k) := by omega
    have hp := pow_lt_pow_left₀ hq0 hh' (by decide : 4≠0)
    nlinarith only [hpow,hp]
  · by_contra! hh
    exact (not_lt_of_ge hpow) (pow_lt_pow_left₀ hq0 hh (by decide : 4≠0))

theorem binary_kloosterman_at_one_bound {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] {χ : K → ℤ} (h0 : χ 0=1) (ha : ∀ x y, χ (x+y)=χ x*χ y)
    (hn : ∃ u, χ u = -1) (hq : 512 ≤ (Fintype.card K : ℤ)) :
    -(Fintype.card K : ℤ) ≤ 4*binaryKloosterman χ 1 ∧
      4*binaryKloosterman χ 1 ≤ (Fintype.card K : ℤ) := by
  apply klo_integer_four_bound hq
  rw [← binary_kloosterman_fourth_moment χ h0 ha (klo_character_orthogonality h0 ha hn)]
  exact Finset.single_le_sum (f := fun a : K => (binaryKloosterman χ a)^4)
    (fun _ _ => by positivity) (Finset.mem_univ (1:K))

theorem klo_ten_pairs_of_identity {q k s : ℤ} {N : ℕ} (hq : 512≤q)
    (hk : -q≤4*k ∧ 4*k≤q) (hs : s=1 ∨ s= -1)
    (he : 4*(N : ℤ)=q-s+3*s*k) : 10 ≤ N := by
  rcases hs with rfl|rfl <;> omega

theorem galois_klo_ten_pairs_of_identity {m N : ℕ} {s : ℤ} (hm : 9 ≤ m)
    [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)]
    (hs : s=1 ∨ s= -1)
    (he : 4*(N : ℤ)=(2:ℤ)^m-s+3*s*binaryKloosterman (kloTraceSign m) 1) :
    10 ≤ N := by
  have hc : Fintype.card (GaloisField 2 m)=2^m := by
    simpa only [Nat.card_eq_fintype_card] using GaloisField.card 2 m (by omega)
  have hcz : (Fintype.card (GaloisField 2 m):ℤ)=(2:ℤ)^m := by exact_mod_cast hc
  have hq : (512 : ℤ) ≤ 2^m := by
    calc
      512=(2:ℤ)^9 := by decide
      _≤(2:ℤ)^m := pow_le_pow_right₀ (by decide) hm
  have hk := binary_kloosterman_at_one_bound (klo_trace_sign_zero m) (klo_trace_sign_add m)
    (klo_trace_sign_nontrivial m) (by simpa only [hcz] using hq)
  rw [hcz] at hk
  exact klo_ten_pairs_of_identity hq hk hs he

end MathFleet.W23.A401119
