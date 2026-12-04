import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.KloMoment
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

/-- Absolute trace polynomial evaluated at x; defined without a finiteness assumption. -/
def asTraceSum (n : ℕ) (x : K) : K := ∑ i ∈ Finset.range n, x^(2^i)

theorem as_square_add (a b : K) : (a+b)^2=a^2+b^2 := by
  change (a+b)^(2^1)=a^(2^1)+b^(2^1)
  rw [add_pow_char_pow]

omit [CharP K 2] in
theorem as_frob_succ (x : K) (n : ℕ) : (x^(2^n))^2=x^(2^(n+1)) := by
  rw [←pow_mul,pow_succ 2 n]

omit [CharP K 2] in
theorem asTraceSum_succ (n : ℕ) (x : K) :
    asTraceSum (n+1) x=asTraceSum n x+x^(2^n) := Finset.sum_range_succ _ _

theorem asTraceSum_shift (n : ℕ) (x : K) :
    (asTraceSum n x)^2+x=asTraceSum (n+1) x := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    calc
      (asTraceSum (n+1) x)^2+x=
          ((asTraceSum n x)^2+x)+x^(2^(n+1)) := by
        rw [asTraceSum_succ,as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [ih,asTraceSum_succ (n+1)]

theorem asTraceSum_square (n : ℕ) (x : K) :
    asTraceSum n (x^2)=(asTraceSum n x)^2 := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    rw [asTraceSum_succ,asTraceSum_succ,as_square_add,ih]
    have h : (x^2)^(2^n)=(x^(2^n))^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [h]

theorem asTraceSum_artinSchreier (n : ℕ) (x : K) :
    asTraceSum n (x^2+x)=x^(2^n)+x := by
  induction n with
  | zero => simp [asTraceSum,CharTwo.add_self_eq_zero]
  | succ n ih =>
    calc
      asTraceSum (n+1) (x^2+x)=((x^(2^n)+x)^2)+(x^2+x) := by
        rw [←asTraceSum_shift,ih]
      _ = (x^(2^(n+1))+(x^2+x^2))+x := by
        rw [as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

omit [CharP K 2] in
theorem asTraceSum_add_length (m n : ℕ) (x : K) :
    asTraceSum (m+n) x=asTraceSum m x+asTraceSum n (x^(2^m)) := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    have h : (x^(2^m))^(2^n)=x^(2^(m+n)) := by rw [←pow_mul,pow_add]
    rw [Nat.add_succ,asTraceSum_succ,ih,asTraceSum_succ,h,add_assoc]

theorem asTraceSum_double_of_fixed {m : ℕ} {x : K} (hx : x^(2^m)=x) :
    asTraceSum (m+m) x=0 := by rw [asTraceSum_add_length,hx,CharTwo.add_self_eq_zero]

/-- Explicit right inverse on the trace-zero subspace once beta has trace one.
The ith weight is a partial trace of beta. -/
def asWeighted (a β : K) : ℕ → K
  | 0 => 0
  | n+1 => asWeighted a β n + asTraceSum n β * a^(2^n)

theorem as_weight_step {W B T b X : K} (ih : W^2+W=B*X+b*T^2) :
    (W+B*X)^2+(W+B*X)=(B^2+b)*X^2+b*(T+X)^2 := by
  have hcancel (u v : K) : (u+v)+u=v := by
    rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  calc
    (W+B*X)^2+(W+B*X)=((W^2+W)+B*X)+(B*X)^2 := by rw [as_square_add]; ring
    _ = b*T^2+B^2*X^2 := by rw [ih,hcancel,mul_pow]
    _ = (B^2*X^2+b*T^2)+(b*X^2+b*X^2) := by
      rw [CharTwo.add_self_eq_zero,add_zero,add_comm]
    _ = (B^2+b)*X^2+b*(T+X)^2 := by rw [as_square_add]; ring

theorem asWeighted_artinSchreier (a β : K) (n : ℕ) :
    (asWeighted a β n)^2+asWeighted a β n=
      asTraceSum n β*a^(2^n)+β*(asTraceSum n a)^2 := by
  induction n with
  | zero => simp [asWeighted,asTraceSum]
  | succ n ih =>
    have hs:=as_weight_step ih
    rw [asTraceSum_shift,as_frob_succ,←asTraceSum_succ] at hs
    exact hs

/-- The Artin–Schreier map has image the trace-zero elements. A trace-one
coefficient supplies an explicit preimage via asWeighted. -/
theorem exists_artinSchreier_iff_trace_zero {n : ℕ} {β : K}
    (hfix : ∀ x : K, x^(2^n)=x) (hβ : asTraceSum n β=1) (a : K) :
    (∃ y : K, y^2+y=a) ↔ asTraceSum n a=0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [asTraceSum_artinSchreier,hfix,CharTwo.add_self_eq_zero]
  · intro ha
    refine ⟨asWeighted a β n,?_⟩
    rw [asWeighted_artinSchreier,hβ,hfix,ha]
    simp

theorem algebraMap_trace_eq_asTraceSum {n : ℕ} (hn : n≠0) (x : GaloisField 2 n) :
    algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) x)=
      asTraceSum n x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,GaloisField.finrank 2 hn,Nat.card_zmod,asTraceSum]

theorem galoisField_artinSchreier_iff {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ asTraceSum n a=0 := by
  obtain ⟨β,hβ⟩ := Algebra.trace_surjective (ZMod 2) (GaloisField 2 n) 1
  have hβ' : asTraceSum n β=1 := by rw [←algebraMap_trace_eq_asTraceSum hn,hβ,map_one]
  apply exists_artinSchreier_iff_trace_zero (β:=β) _ hβ'
  intro x
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  rw [←GaloisField.card 2 n hn,Nat.card_eq_fintype_card,FiniteField.pow_card]

theorem galoisField_artinSchreier_iff_algebraTrace {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ Algebra.trace (ZMod 2) (GaloisField 2 n) a=0 := by
  rw [galoisField_artinSchreier_iff hn,←algebraMap_trace_eq_asTraceSum hn]
  constructor
  · intro h
    apply (algebraMap (ZMod 2) (GaloisField 2 n)).injective
    simpa only [map_zero] using h
  · intro h
    rw [h,map_zero]

end

section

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

end

end MathFleet.W23.A401119
