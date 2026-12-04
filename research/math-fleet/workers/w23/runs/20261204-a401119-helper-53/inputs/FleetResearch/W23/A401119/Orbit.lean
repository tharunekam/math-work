import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import Mathlib

/-! Source-preserving bounded research integration for oeis-a401119 (@max-otc). Joint degree-eight and degree-twelve projection, normalized finite arithmetic, and the exact 361-representative cover. -/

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

theorem exists_thirteenth_unity_in_twelve :
    ∃ ζ : GaloisField 2 12, ζ ≠ 1 ∧ ζ^13 = 1 := by
  let K := GaloisField 2 12
  obtain ⟨v,hv⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Kˣ)).mp inferInstance
  have hcard : Nat.card K = 4096 := GaloisField.card 2 12 (by decide)
  have hv' : orderOf v = 4095 := by rw [hv,Nat.card_units,hcard]
  let u := v^(orderOf v / 13)
  have hu : orderOf u = 13 := by
    apply orderOf_pow_orderOf_div
    · rw [hv']
      decide
    · rw [hv']
      decide
  refine ⟨(u : K),?_,?_⟩
  · intro h
    have h1 : u=1 := Units.ext h
    rw [h1,orderOf_one] at hu
    omega
  · have h := pow_orderOf_eq_one u
    rw [hu] at h
    exact congrArg Units.val h

theorem phi13_root_relation {K : Type*} [Field K] [CharP K 2] {ζ : K}
    (hz : ζ ≠ 1) (hp : ζ^13 = 1) :
    ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11 := by
  let S := 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11
  have h : (ζ-1)*(S+ζ^12)=0 := by
    calc
      _ = ζ^13-1 := by dsimp [S]; ring
      _ = 0 := sub_eq_zero.mpr hp
  have h0 : S+ζ^12=0 := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hz)
  exact (CharTwo.add_eq_zero.mp h0).symm

theorem exists_phi13_root :
    ∃ ζ : GaloisField 2 12, ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11 := by
  obtain ⟨ζ,hz,hp⟩ := exists_thirteenth_unity_in_twelve
  exact ⟨ζ,phi13_root_relation hz hp⟩

end

section

open OMA.S_oeis_a401119

variable {K : Type*} [Field K] [CharP K 2]

theorem kasami_thirteen_derivative_polynomial (x : K) :
    (x + 1) ^ 13 + x ^ 13 =
      (x ^ 2 + x) ^ 4 * (x ^ 2 + x) ^ 2 + (x ^ 2 + x) ^ 4 * (x ^ 2 + x) +
        (x ^ 2 + x) ^ 2 + (x ^ 2 + x) + 1 := by
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  linear_combination (x ^ 13 + 6 * x ^ 12 + 36 * x ^ 11 + 135 * x ^ 10 + 345 * x ^ 9 + 631 * x ^ 8 + 850 * x ^ 7 + 855 * x ^ 6 + 643 * x ^ 5 + 357 * x ^ 4 + 142 * x ^ 3 + 38 * x ^ 2 + 6 * x) * hchar

theorem kasami_six_fiber_certificate [Finite K] (b t : K)
    (hb : b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0) (ht : t ^ 2 + t = b) :
    6 ≤ (differenceFiber 13 (1 : K) (b ^ 2)).ncard := by
  classical
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  have hneq {x y c : K} (h : (x - y) * c = 1) : x ≠ y := by
    intro he
    rw [he, sub_self, zero_mul] at h
    exact zero_ne_one h
  have hD0 : ((t) + 1) ^ 13 + (t) ^ 13 = b ^ 2 := by
    have hz : (t) ^ 2 + (t) = (b) := by
      linear_combination (1) * ht
    have hz4 : (b) ^ 4 = (b ^ 3 + b ^ 2 + b + 1) := by
      calc
        (b) ^ 4 = ((b) ^ 2) ^ 2 := by ring
        _ = (b ^ 2) ^ 2 := by rfl
        _ = (b ^ 3 + b ^ 2 + b + 1) := by
          linear_combination (1) * hb + (-b ^ 3 - b ^ 2 - b - 1) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4]
    linear_combination (b + 1) * hb
  have hD1 : ((t + 1) + 1) ^ 13 + (t + 1) ^ 13 = b ^ 2 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD0
  have hD2 : ((t + b ^ 4) + 1) ^ 13 + (t + b ^ 4) ^ 13 = b ^ 2 := by
    have hz : (t + b ^ 4) ^ 2 + (t + b ^ 4) = (b ^ 2 + 1) := by
      linear_combination (1) * ht + (2 * t + b ^ 4 - b ^ 3 + 1) * hb + (-b ^ 3 * t - b ^ 2 * t - b * t - t - b ^ 2 - 1) * hchar
    have hz2 : (b ^ 2 + 1) ^ 2 = (b ^ 3 + b ^ 2 + b) := by
      linear_combination (1) * hb + (-b ^ 3 - b) * hchar
    have hz4 : (b ^ 2 + 1) ^ 4 = (b ^ 3 + 1) := by
      calc
        (b ^ 2 + 1) ^ 4 = ((b ^ 2 + 1) ^ 2) ^ 2 := by ring
        _ = (b ^ 3 + b ^ 2 + b) ^ 2 := by rw [hz2]
        _ = (b ^ 3 + 1) := by
          linear_combination (b ^ 2 + b + 1) * hb + (-b ^ 3 - b ^ 2 - b - 1) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4, hz2]
    linear_combination (b ^ 2 + b - 1) * hb + (b ^ 3 + b ^ 2 + b + 2) * hchar
  have hD3 : ((t + b ^ 4 + 1) + 1) ^ 13 + (t + b ^ 4 + 1) ^ 13 = b ^ 2 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD2
  have hD4 : ((b ^ 2 * t + b ^ 3) + 1) ^ 13 + (b ^ 2 * t + b ^ 3) ^ 13 = b ^ 2 := by
    have hz : (b ^ 2 * t + b ^ 3) ^ 2 + (b ^ 2 * t + b ^ 3) = (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) := by
      linear_combination (b ^ 4) * ht + (2 * b * t - 3 * t + b ^ 2 - 1) * hb + (b ^ 2 * t + t) * hchar
    have hz2 : (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 2 = (b ^ 2 * t + b * t + t + b ^ 3 + 1) := by
      linear_combination (b ^ 6 + 2 * b ^ 4 + 2 * b ^ 3 + b ^ 2 + 2 * b + 1) * ht + (b ^ 2 * t - b * t + 2 * t + b ^ 3 + b + 2) * hb + (-b ^ 2 * t - t - b ^ 3 - 1) * hchar
    have hz4 : (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 4 = (b ^ 3 * t + b * t + b ^ 3) := by
      calc
        (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 4 = ((b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 2) ^ 2 := by ring
        _ = (b ^ 2 * t + b * t + t + b ^ 3 + 1) ^ 2 := by rw [hz2]
        _ = (b ^ 3 * t + b * t + b ^ 3) := by
          linear_combination (b ^ 4 + 2 * b ^ 3 + 3 * b ^ 2 + 2 * b + 1) * ht + (2 * b * t - t + b ^ 2 + 1) * hb + (-b ^ 3 * t - b ^ 2 * t - b * t + t + b ^ 3) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4, hz2]
    linear_combination (b ^ 6 + b ^ 5 + 3 * b ^ 4 + 3 * b ^ 3 + 2 * b ^ 2 + 2 * b) * ht + (2 * b ^ 2 * t - 2 * b * t + 2 * t + b ^ 3 + 2 * b ^ 2 + 1) * hb + (-b ^ 2 * t + b * t + b ^ 3 - b ^ 2 + 1) * hchar
  have hD5 : ((b ^ 2 * t + b ^ 3 + 1) + 1) ^ 13 + (b ^ 2 * t + b ^ 3 + 1) ^ 13 = b ^ 2 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD4
  have h01 : (t) ≠ (t + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have h02 : (t) ≠ (t + b ^ 4) := by
    apply hneq (c := b)
    linear_combination (-b + 1) * hb + (-1) * hchar
  have h03 : (t) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := b ^ 3 + b + 1)
    linear_combination (-b ^ 3 + b ^ 2 - b) * hb + (-1) * hchar
  have h04 : (t) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 3 * t + b * t + t + b ^ 3 + b)
    linear_combination (-b ^ 5 - b ^ 2 + b + 1) * ht + (-b ^ 2 * t + b * t - t - 2 * b ^ 2 + 2 * b - 1) * hb + (b ^ 2 * t + b ^ 2) * hchar
  have h05 : (t) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 2 * t + b * t + t + 1)
    linear_combination (-b ^ 4 - b ^ 3 + b + 1) * ht + (-b * t + t - b) * hb + (-b ^ 2 * t - b * t - t + b ^ 2 + b - 1) * hchar
  have h12 : (t + 1) ≠ (t + b ^ 4) := by
    apply hneq (c := b ^ 3 + b + 1)
    linear_combination (-b ^ 3 + b ^ 2 - b) * hb + (b ^ 3 + b) * hchar
  have h13 : (t + 1) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := b)
    linear_combination (-b + 1) * hb + (-1) * hchar
  have h14 : (t + 1) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 2 * t + b * t + t + 1)
    linear_combination (-b ^ 4 - b ^ 3 + b + 1) * ht + (-b * t + t - b) * hb + (b ^ 2 + b) * hchar
  have h15 : (t + 1) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 3 * t + b * t + t + b ^ 3 + b)
    linear_combination (-b ^ 5 - b ^ 2 + b + 1) * ht + (-b ^ 2 * t + b * t - t - 2 * b ^ 2 + 2 * b - 1) * hb + (b ^ 2 * t + b ^ 2) * hchar
  have h23 : (t + b ^ 4) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have h24 : (t + b ^ 4) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b * t + b ^ 2 + b + 1)
    linear_combination (-b ^ 3 + b) * ht + (b * t - 3 * t + b ^ 2 - b - 1) * hb + (b ^ 3 * t + b ^ 2 * t + b * t + 2 * t + b ^ 2 + b) * hchar
  have h25 : (t + b ^ 4) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 2 * t + b ^ 3 + 1)
    linear_combination (-b ^ 4 + b ^ 2) * ht + (b ^ 2 * t - 3 * b * t + 3 * t + b ^ 3 - 2 * b ^ 2 + 2) * hb + (-2 * b ^ 2 * t - t - b ^ 3 - b - 2) * hchar
  have h34 : (t + b ^ 4 + 1) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 2 * t + b ^ 3 + 1)
    linear_combination (-b ^ 4 + b ^ 2) * ht + (b ^ 2 * t - 3 * b * t + 3 * t + b ^ 3 - 2 * b ^ 2 + 2) * hb + (-b ^ 2 * t - t - b - 1) * hchar
  have h35 : (t + b ^ 4 + 1) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b * t + b ^ 2 + b + 1)
    linear_combination (-b ^ 3 + b) * ht + (b * t - 3 * t + b ^ 2 - b - 1) * hb + (b ^ 3 * t + b ^ 2 * t + b * t + 2 * t + b ^ 2 + b) * hchar
  have h45 : (b ^ 2 * t + b ^ 3) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have hnot0 : (t) ∉ ({(t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h01, h02, h03, h04, h05⟩
  have hnot1 : (t + 1) ∉ ({(t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h12, h13, h14, h15⟩
  have hnot2 : (t + b ^ 4) ∉ ({(t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h23, h24, h25⟩
  have hnot3 : (t + b ^ 4 + 1) ∉ ({(b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h34, h35⟩
  have hsize : ({(t), (t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem hnot0, Set.ncard_insert_of_notMem hnot1, Set.ncard_insert_of_notMem hnot2, Set.ncard_insert_of_notMem hnot3, Set.ncard_pair h45]
  have hsub : ({(t), (t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) ⊆ differenceFiber 13 1 (b ^ 2) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hD0
    · exact hD1
    · exact hD2
    · exact hD3
    · exact hD4
    · exact hD5
  rw [← hsize]
  exact Set.ncard_le_ncard hsub

theorem exists_nontrivial_fifth_root_256 :
    ∃ b : GaloisField 2 8, b ≠ 1 ∧ b ^ 5 = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdiv : 5 ∣ Nat.card (GaloisField 2 8)ˣ := by
    rw [Nat.card_units, GaloisField.card 2 8 (by decide : (8 : ℕ) ≠ 0)]
    decide
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField 2 8)ˣ) 5 hdiv
  refine ⟨(u : GaloisField 2 8), ?_, ?_⟩
  · intro h
    have h1 : u = 1 := Units.ext h
    simp [h1] at hu
  · have h5 : u ^ 5 = 1 := by rw [← hu, pow_orderOf_eq_one]
    have h := congrArg (fun v : (GaloisField 2 8)ˣ => (v : GaloisField 2 8)) h5
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h

theorem six_le_diffUnif_eight_thirteen : 6 ≤ diffUnif 8 13 := by
  obtain ⟨b, hb1, hb5⟩ := exists_nontrivial_fifth_root_256
  have hb : b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0 := by
    have h : (b - 1) * (b ^ 4 + b ^ 3 + b ^ 2 + b + 1) = 0 := by
      calc
        _ = b ^ 5 - 1 := by ring
        _ = 0 := by rw [hb5, sub_self]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hb1)
  have hfixed : b ^ (2 ^ 4) = b := by
    calc
      _ = (b ^ 5) ^ 3 * b := by ring
      _ = b := by rw [hb5, one_pow, one_mul]
  obtain ⟨t, ht⟩ := (galoisField_artinSchreier_iff (n := 8) (by decide) b).mpr
    (asTraceSum_double_of_fixed (m := 4) hfixed)
  exact (kasami_six_fiber_certificate b t hb ht).trans
    (ncard_differenceFiber_le_diffUnif 8 13 1 (b ^ 2) one_ne_zero)

end

section

variable {K : Type*} [Field K] [CharP K 2]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_307 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^307+x^307=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 16)^1=V 16 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 16 16 16 256 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_4 := phi13_pow_step ι ζ hζ 16 256 256 8 2 2 p0_2 p0_2 (by decide +kernel)
  have p0_8 := phi13_pow_step ι ζ hζ 16 8 8 64 4 4 p0_4 p0_4 (by decide +kernel)
  have p0_9 := phi13_pow_step ι ζ hζ 16 64 16 1024 8 1 p0_8 p0_1 (by decide +kernel)
  have p0_18 := phi13_pow_step ι ζ hζ 16 1024 1024 128 9 9 p0_9 p0_9 (by decide +kernel)
  have p0_19 := phi13_pow_step ι ζ hζ 16 128 16 2048 18 1 p0_18 p0_1 (by decide +kernel)
  have p0_38 := phi13_pow_step ι ζ hζ 16 2048 2048 512 19 19 p0_19 p0_19 (by decide +kernel)
  have p0_76 := phi13_pow_step ι ζ hζ 16 512 512 32 38 38 p0_38 p0_38 (by decide +kernel)
  have p0_152 := phi13_pow_step ι ζ hζ 16 32 32 1024 76 76 p0_76 p0_76 (by decide +kernel)
  have p0_153 := phi13_pow_step ι ζ hζ 16 1024 16 2 152 1 p0_152 p0_1 (by decide +kernel)
  have p0_306 := phi13_pow_step ι ζ hζ 16 2 2 4 153 153 p0_153 p0_153 (by decide +kernel)
  have p0_307 := phi13_pow_step ι ζ hζ 16 4 16 64 306 1 p0_306 p0_1 (by decide +kernel)
  have p1_1 : (V 17)^1=V 17 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 17 17 17 257 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_4 := phi13_pow_step ι ζ hζ 17 257 257 9 2 2 p1_2 p1_2 (by decide +kernel)
  have p1_8 := phi13_pow_step ι ζ hζ 17 9 9 65 4 4 p1_4 p1_4 (by decide +kernel)
  have p1_9 := phi13_pow_step ι ζ hζ 17 65 17 1105 8 1 p1_8 p1_1 (by decide +kernel)
  have p1_18 := phi13_pow_step ι ζ hζ 17 1105 1105 3710 9 9 p1_9 p1_9 (by decide +kernel)
  have p1_19 := phi13_pow_step ι ζ hζ 17 3710 17 2457 18 1 p1_18 p1_1 (by decide +kernel)
  have p1_38 := phi13_pow_step ι ζ hζ 17 2457 2457 843 19 19 p1_19 p1_19 (by decide +kernel)
  have p1_76 := phi13_pow_step ι ζ hζ 17 843 843 3986 38 38 p1_38 p1_38 (by decide +kernel)
  have p1_152 := phi13_pow_step ι ζ hζ 17 3986 3986 942 76 76 p1_76 p1_76 (by decide +kernel)
  have p1_153 := phi13_pow_step ι ζ hζ 17 942 17 1712 152 1 p1_152 p1_1 (by decide +kernel)
  have p1_306 := phi13_pow_step ι ζ hζ 17 1712 1712 1442 153 153 p1_153 p1_153 (by decide +kernel)
  have p1_307 := phi13_pow_step ι ζ hζ 17 1442 17 127 306 1 p1_306 p1_1 (by decide +kernel)
  have p2_1 : (V 400)^1=V 400 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 400 400 400 266 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_4 := phi13_pow_step ι ζ hζ 400 266 266 76 2 2 p2_2 p2_2 (by decide +kernel)
  have p2_8 := phi13_pow_step ι ζ hζ 400 76 76 4015 4 4 p2_4 p2_4 (by decide +kernel)
  have p2_9 := phi13_pow_step ι ζ hζ 400 4015 400 564 8 1 p2_8 p2_1 (by decide +kernel)
  have p2_18 := phi13_pow_step ι ζ hζ 400 564 564 1328 9 9 p2_9 p2_9 (by decide +kernel)
  have p2_19 := phi13_pow_step ι ζ hζ 400 1328 400 1216 18 1 p2_18 p2_1 (by decide +kernel)
  have p2_38 := phi13_pow_step ι ζ hζ 400 1216 1216 3965 19 19 p2_19 p2_19 (by decide +kernel)
  have p2_76 := phi13_pow_step ι ζ hζ 400 3965 3965 2054 38 38 p2_38 p2_38 (by decide +kernel)
  have p2_152 := phi13_pow_step ι ζ hζ 400 2054 2054 532 76 76 p2_76 p2_76 (by decide +kernel)
  have p2_153 := phi13_pow_step ι ζ hζ 400 532 400 166 152 1 p2_152 p2_1 (by decide +kernel)
  have p2_306 := phi13_pow_step ι ζ hζ 400 166 166 1046 153 153 p2_153 p2_153 (by decide +kernel)
  have p2_307 := phi13_pow_step ι ζ hζ 400 1046 400 941 306 1 p2_306 p2_1 (by decide +kernel)
  have p3_1 : (V 401)^1=V 401 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 401 401 401 267 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_4 := phi13_pow_step ι ζ hζ 401 267 267 77 2 2 p3_2 p3_2 (by decide +kernel)
  have p3_8 := phi13_pow_step ι ζ hζ 401 77 77 4014 4 4 p3_4 p3_4 (by decide +kernel)
  have p3_9 := phi13_pow_step ι ζ hζ 401 4014 401 3082 8 1 p3_8 p3_1 (by decide +kernel)
  have p3_18 := phi13_pow_step ι ζ hζ 401 3082 3082 708 9 9 p3_9 p3_9 (by decide +kernel)
  have p3_19 := phi13_pow_step ι ζ hζ 401 708 401 2200 18 1 p3_18 p3_1 (by decide +kernel)
  have p3_38 := phi13_pow_step ι ζ hζ 401 2200 2200 834 19 19 p3_19 p3_19 (by decide +kernel)
  have p3_76 := phi13_pow_step ι ζ hζ 401 834 834 4051 38 38 p3_38 p3_38 (by decide +kernel)
  have p3_152 := phi13_pow_step ι ζ hζ 401 4051 4051 3152 76 76 p3_76 p3_76 (by decide +kernel)
  have p3_153 := phi13_pow_step ι ζ hζ 401 3152 401 3834 152 1 p3_152 p3_1 (by decide +kernel)
  have p3_306 := phi13_pow_step ι ζ hζ 401 3834 3834 2073 153 153 p3_153 p3_153 (by decide +kernel)
  have p3_307 := phi13_pow_step ι ζ hζ 401 2073 401 914 306 1 p3_306 p3_1 (by decide +kernel)
  have p4_1 : (V 3462)^1=V 3462 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 3462 3462 3462 670 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_4 := phi13_pow_step ι ζ hζ 3462 670 670 374 2 2 p4_2 p4_2 (by decide +kernel)
  have p4_8 := phi13_pow_step ι ζ hζ 3462 374 374 2787 4 4 p4_4 p4_4 (by decide +kernel)
  have p4_9 := phi13_pow_step ι ζ hζ 3462 2787 3462 1196 8 1 p4_8 p4_1 (by decide +kernel)
  have p4_18 := phi13_pow_step ι ζ hζ 3462 1196 1196 1234 9 9 p4_9 p4_9 (by decide +kernel)
  have p4_19 := phi13_pow_step ι ζ hζ 3462 1234 3462 1928 18 1 p4_18 p4_1 (by decide +kernel)
  have p4_38 := phi13_pow_step ι ζ hζ 3462 1928 1928 234 19 19 p4_19 p4_19 (by decide +kernel)
  have p4_76 := phi13_pow_step ι ζ hζ 3462 234 234 3001 38 38 p4_38 p4_38 (by decide +kernel)
  have p4_152 := phi13_pow_step ι ζ hζ 3462 3001 3001 1899 76 76 p4_76 p4_76 (by decide +kernel)
  have p4_153 := phi13_pow_step ι ζ hζ 3462 1899 3462 1812 152 1 p4_152 p4_1 (by decide +kernel)
  have p4_306 := phi13_pow_step ι ζ hζ 3462 1812 1812 440 153 153 p4_153 p4_153 (by decide +kernel)
  have p4_307 := phi13_pow_step ι ζ hζ 3462 440 3462 450 306 1 p4_306 p4_1 (by decide +kernel)
  have p5_1 : (V 3463)^1=V 3463 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 3463 3463 3463 671 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_4 := phi13_pow_step ι ζ hζ 3463 671 671 375 2 2 p5_2 p5_2 (by decide +kernel)
  have p5_8 := phi13_pow_step ι ζ hζ 3463 375 375 2786 4 4 p5_4 p5_4 (by decide +kernel)
  have p5_9 := phi13_pow_step ι ζ hζ 3463 2786 3463 968 8 1 p5_8 p5_1 (by decide +kernel)
  have p5_18 := phi13_pow_step ι ζ hζ 3463 968 968 3989 9 9 p5_9 p5_9 (by decide +kernel)
  have p5_19 := phi13_pow_step ι ζ hζ 3463 3989 3463 3903 18 1 p5_18 p5_1 (by decide +kernel)
  have p5_38 := phi13_pow_step ι ζ hζ 3463 3903 3903 2045 19 19 p5_19 p5_19 (by decide +kernel)
  have p5_76 := phi13_pow_step ι ζ hζ 3463 2045 2045 2564 38 38 p5_38 p5_38 (by decide +kernel)
  have p5_152 := phi13_pow_step ι ζ hζ 3463 2564 2564 560 76 76 p5_76 p5_76 (by decide +kernel)
  have p5_153 := phi13_pow_step ι ζ hζ 3463 560 3463 1603 152 1 p5_152 p5_1 (by decide +kernel)
  have p5_306 := phi13_pow_step ι ζ hζ 3463 1603 1603 3930 153 153 p5_153 p5_153 (by decide +kernel)
  have p5_307 := phi13_pow_step ι ζ hζ 3463 3930 3463 509 306 1 p5_306 p5_1 (by decide +kernel)
  have a0 : V 16+1=V 17 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 16 1 17 (by decide +kernel)
  have d0 : (V 16+1)^307+(V 16)^307=V 63 := by
    rw [a0]
    change (phi13WordVal ι ζ 17)^307+(phi13WordVal ι ζ 16)^307=phi13WordVal ι ζ 63
    rw [p1_307,p0_307]
    exact phi13_add_words ι ζ 127 64 63 (by decide +kernel)
  have d1 : (V 17+1)^307+(V 17)^307=V 63 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 400+1=V 401 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 400 1 401 (by decide +kernel)
  have d2 : (V 400+1)^307+(V 400)^307=V 63 := by
    rw [a2]
    change (phi13WordVal ι ζ 401)^307+(phi13WordVal ι ζ 400)^307=phi13WordVal ι ζ 63
    rw [p3_307,p2_307]
    exact phi13_add_words ι ζ 914 941 63 (by decide +kernel)
  have d3 : (V 401+1)^307+(V 401)^307=V 63 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 3462+1=V 3463 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3462 1 3463 (by decide +kernel)
  have d4 : (V 3462+1)^307+(V 3462)^307=V 63 := by
    rw [a4]
    change (phi13WordVal ι ζ 3463)^307+(phi13WordVal ι ζ 3462)^307=phi13WordVal ι ζ 63
    rw [p5_307,p4_307]
    exact phi13_add_words ι ζ 509 450 63 (by decide +kernel)
  have d5 : (V 3463+1)^307+(V 3463)^307=V 63 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 16,V 17,V 400,V 401,V 3462,V 3463]
  have hmem (i : Fin 6) : (f i+1)^307+(f i)^307=V 63 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 17 16 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 400 16 384 2709 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 400 17 385 3363 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 401 16 385 3363 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 401 17 384 2709 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 401 400 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 3462 16 3478 3446 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 3462 17 3479 860 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 3462 400 3094 3384 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 3462 401 3095 3487 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 3463 16 3479 860 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 3463 17 3478 3446 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 3463 400 3095 3487 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 3463 401 3094 3384 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 3463 3462 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 63,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_209 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^209+x^209=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 260)^1=V 260 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 260 260 260 24 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 260 24 260 1951 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 260 1951 1951 511 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_12 := phi13_pow_step ι ζ hζ 260 511 511 2720 6 6 p0_6 p0_6 (by decide +kernel)
  have p0_13 := phi13_pow_step ι ζ hζ 260 2720 260 2772 12 1 p0_12 p0_1 (by decide +kernel)
  have p0_26 := phi13_pow_step ι ζ hζ 260 2772 2772 3277 13 13 p0_13 p0_13 (by decide +kernel)
  have p0_52 := phi13_pow_step ι ζ hζ 260 3277 3277 3372 26 26 p0_26 p0_26 (by decide +kernel)
  have p0_104 := phi13_pow_step ι ζ hζ 260 3372 3372 1752 52 52 p0_52 p0_52 (by decide +kernel)
  have p0_208 := phi13_pow_step ι ζ hζ 260 1752 1752 3613 104 104 p0_104 p0_104 (by decide +kernel)
  have p0_209 := phi13_pow_step ι ζ hζ 260 3613 260 1285 208 1 p0_208 p0_1 (by decide +kernel)
  have p1_1 : (V 261)^1=V 261 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 261 261 261 25 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 261 25 261 1666 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 261 1666 1666 166 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_12 := phi13_pow_step ι ζ hζ 261 166 166 1046 6 6 p1_6 p1_6 (by decide +kernel)
  have p1_13 := phi13_pow_step ι ζ hζ 261 1046 261 622 12 1 p1_12 p1_1 (by decide +kernel)
  have p1_26 := phi13_pow_step ι ζ hζ 261 622 622 2955 13 13 p1_13 p1_13 (by decide +kernel)
  have p1_52 := phi13_pow_step ι ζ hζ 261 2955 2955 623 26 26 p1_26 p1_26 (by decide +kernel)
  have p1_104 := phi13_pow_step ι ζ hζ 261 623 623 2954 52 52 p1_52 p1_52 (by decide +kernel)
  have p1_208 := phi13_pow_step ι ζ hζ 261 2954 2954 622 104 104 p1_104 p1_104 (by decide +kernel)
  have p1_209 := phi13_pow_step ι ζ hζ 261 622 261 1477 208 1 p1_208 p1_1 (by decide +kernel)
  have p2_1 : (V 2080)^1=V 2080 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 2080 2080 2080 1536 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 2080 1536 2080 390 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 2080 390 390 30 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_12 := phi13_pow_step ι ζ hζ 2080 30 30 340 6 6 p2_6 p2_6 (by decide +kernel)
  have p2_13 := phi13_pow_step ι ζ hζ 2080 340 2080 2772 12 1 p2_12 p2_1 (by decide +kernel)
  have p2_26 := phi13_pow_step ι ζ hζ 2080 2772 2772 3277 13 13 p2_13 p2_13 (by decide +kernel)
  have p2_52 := phi13_pow_step ι ζ hζ 2080 3277 3277 3372 26 26 p2_26 p2_26 (by decide +kernel)
  have p2_104 := phi13_pow_step ι ζ hζ 2080 3372 3372 1752 52 52 p2_52 p2_52 (by decide +kernel)
  have p2_208 := phi13_pow_step ι ζ hζ 2080 1752 1752 3613 104 104 p2_104 p2_104 (by decide +kernel)
  have p2_209 := phi13_pow_step ι ζ hζ 2080 3613 2080 2089 208 1 p2_208 p2_1 (by decide +kernel)
  have p3_1 : (V 2081)^1=V 2081 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 2081 2081 2081 1537 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 2081 1537 2081 4007 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 2081 4007 4007 1727 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_12 := phi13_pow_step ι ζ hζ 2081 1727 1727 1527 6 6 p3_6 p3_6 (by decide +kernel)
  have p3_13 := phi13_pow_step ι ζ hζ 2081 1527 2081 623 12 1 p3_12 p3_1 (by decide +kernel)
  have p3_26 := phi13_pow_step ι ζ hζ 2081 623 623 2954 13 13 p3_13 p3_13 (by decide +kernel)
  have p3_52 := phi13_pow_step ι ζ hζ 2081 2954 2954 622 26 26 p3_26 p3_26 (by decide +kernel)
  have p3_104 := phi13_pow_step ι ζ hζ 2081 622 622 2955 52 52 p3_52 p3_52 (by decide +kernel)
  have p3_208 := phi13_pow_step ι ζ hζ 2081 2955 2955 623 104 104 p3_104 p3_104 (by decide +kernel)
  have p3_209 := phi13_pow_step ι ζ hζ 2081 623 2081 2281 208 1 p3_208 p3_1 (by decide +kernel)
  have p4_1 : (V 3250)^1=V 3250 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 3250 3250 3250 1926 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 3250 1926 3250 3495 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 3250 3495 3495 1695 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_12 := phi13_pow_step ι ζ hζ 3250 1695 1695 503 6 6 p4_6 p4_6 (by decide +kernel)
  have p4_13 := phi13_pow_step ι ζ hζ 3250 503 3250 580 12 1 p4_12 p4_1 (by decide +kernel)
  have p4_26 := phi13_pow_step ι ζ hζ 3250 580 580 4047 13 13 p4_13 p4_13 (by decide +kernel)
  have p4_52 := phi13_pow_step ι ζ hζ 3250 4047 4047 3328 26 26 p4_26 p4_26 (by decide +kernel)
  have p4_104 := phi13_pow_step ι ζ hζ 3250 3328 3328 648 52 52 p4_52 p4_52 (by decide +kernel)
  have p4_208 := phi13_pow_step ι ζ hζ 3250 648 648 98 104 104 p4_104 p4_104 (by decide +kernel)
  have p4_209 := phi13_pow_step ι ζ hζ 3250 98 3250 945 208 1 p4_208 p4_1 (by decide +kernel)
  have p5_1 : (V 3251)^1=V 3251 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 3251 3251 3251 1927 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 3251 1927 3251 1682 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 3251 1682 1682 422 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_12 := phi13_pow_step ι ζ hζ 3251 422 422 1054 6 6 p5_6 p5_6 (by decide +kernel)
  have p5_13 := phi13_pow_step ι ζ hζ 3251 1054 3251 2192 12 1 p5_12 p5_1 (by decide +kernel)
  have p5_26 := phi13_pow_step ι ζ hζ 3251 2192 2192 770 13 13 p5_13 p5_13 (by decide +kernel)
  have p5_52 := phi13_pow_step ι ζ hζ 3251 770 770 44 26 26 p5_26 p5_26 (by decide +kernel)
  have p5_104 := phi13_pow_step ι ζ hζ 3251 44 44 1104 52 52 p5_52 p5_52 (by decide +kernel)
  have p5_208 := phi13_pow_step ι ζ hζ 3251 1104 1104 3711 104 104 p5_104 p5_104 (by decide +kernel)
  have p5_209 := phi13_pow_step ι ζ hζ 3251 3711 3251 881 208 1 p5_208 p5_1 (by decide +kernel)
  have a0 : V 260+1=V 261 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 260 1 261 (by decide +kernel)
  have d0 : (V 260+1)^209+(V 260)^209=V 192 := by
    rw [a0]
    change (phi13WordVal ι ζ 261)^209+(phi13WordVal ι ζ 260)^209=phi13WordVal ι ζ 192
    rw [p1_209,p0_209]
    exact phi13_add_words ι ζ 1477 1285 192 (by decide +kernel)
  have d1 : (V 261+1)^209+(V 261)^209=V 192 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 2080+1=V 2081 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 2080 1 2081 (by decide +kernel)
  have d2 : (V 2080+1)^209+(V 2080)^209=V 192 := by
    rw [a2]
    change (phi13WordVal ι ζ 2081)^209+(phi13WordVal ι ζ 2080)^209=phi13WordVal ι ζ 192
    rw [p3_209,p2_209]
    exact phi13_add_words ι ζ 2281 2089 192 (by decide +kernel)
  have d3 : (V 2081+1)^209+(V 2081)^209=V 192 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 3250+1=V 3251 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3250 1 3251 (by decide +kernel)
  have d4 : (V 3250+1)^209+(V 3250)^209=V 192 := by
    rw [a4]
    change (phi13WordVal ι ζ 3251)^209+(phi13WordVal ι ζ 3250)^209=phi13WordVal ι ζ 192
    rw [p5_209,p4_209]
    exact phi13_add_words ι ζ 881 945 192 (by decide +kernel)
  have d5 : (V 3251+1)^209+(V 3251)^209=V 192 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 260,V 261,V 2080,V 2081,V 3250,V 3251]
  have hmem (i : Fin 6) : (f i+1)^209+(f i)^209=V 192 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 261 260 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 2080 260 2340 4092 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 2080 261 2341 3277 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 2081 260 2341 3277 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 2081 261 2340 4092 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 2081 2080 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 3250 260 3510 2728 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 3250 261 3511 2046 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 3250 2080 1170 7 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 3250 2081 1171 1364 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 3251 260 3511 2046 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 3251 261 3510 2728 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 3251 2080 1171 1364 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 3251 2081 1170 7 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 3251 3250 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 192,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_89 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^89+x^89=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 3834)^1=V 3834 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 3834 3834 3834 2073 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_4 := phi13_pow_step ι ζ hζ 3834 2073 2073 833 2 2 p0_2 p0_2 (by decide +kernel)
  have p0_5 := phi13_pow_step ι ζ hζ 3834 833 3834 256 4 1 p0_4 p0_1 (by decide +kernel)
  have p0_10 := phi13_pow_step ι ζ hζ 3834 256 256 8 5 5 p0_5 p0_5 (by decide +kernel)
  have p0_11 := phi13_pow_step ι ζ hζ 3834 8 3834 2092 10 1 p0_10 p0_1 (by decide +kernel)
  have p0_22 := phi13_pow_step ι ζ hζ 3834 2092 2092 1616 11 11 p0_11 p0_11 (by decide +kernel)
  have p0_44 := phi13_pow_step ι ζ hζ 3834 1616 1616 3679 22 22 p0_22 p0_22 (by decide +kernel)
  have p0_88 := phi13_pow_step ι ζ hζ 3834 3679 3679 3082 44 44 p0_44 p0_44 (by decide +kernel)
  have p0_89 := phi13_pow_step ι ζ hζ 3834 3082 3834 4025 88 1 p0_88 p0_1 (by decide +kernel)
  have p1_1 : (V 3835)^1=V 3835 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 3835 3835 3835 2072 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_4 := phi13_pow_step ι ζ hζ 3835 2072 2072 832 2 2 p1_2 p1_2 (by decide +kernel)
  have p1_5 := phi13_pow_step ι ζ hζ 3835 832 3835 3258 4 1 p1_4 p1_1 (by decide +kernel)
  have p1_10 := phi13_pow_step ι ζ hζ 3835 3258 3258 1990 5 5 p1_5 p1_5 (by decide +kernel)
  have p1_11 := phi13_pow_step ι ζ hζ 3835 1990 3835 1338 10 1 p1_10 p1_1 (by decide +kernel)
  have p1_22 := phi13_pow_step ι ζ hζ 3835 1338 1338 1484 11 11 p1_11 p1_11 (by decide +kernel)
  have p1_44 := phi13_pow_step ι ζ hζ 3835 1484 1484 3877 22 22 p1_22 p1_22 (by decide +kernel)
  have p1_88 := phi13_pow_step ι ζ hζ 3835 3877 3877 1721 44 44 p1_44 p1_44 (by decide +kernel)
  have p1_89 := phi13_pow_step ι ζ hζ 3835 1721 3835 3954 88 1 p1_88 p1_1 (by decide +kernel)
  have p2_1 : (V 4084)^1=V 4084 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 4084 4084 4084 2117 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_4 := phi13_pow_step ι ζ hζ 4084 2117 2117 3566 2 2 p2_2 p2_2 (by decide +kernel)
  have p2_5 := phi13_pow_step ι ζ hζ 4084 3566 4084 73 4 1 p2_4 p2_1 (by decide +kernel)
  have p2_10 := phi13_pow_step ι ζ hζ 4084 73 73 4030 5 5 p2_5 p2_5 (by decide +kernel)
  have p2_11 := phi13_pow_step ι ζ hζ 4084 4030 4084 2798 10 1 p2_10 p2_1 (by decide +kernel)
  have p2_22 := phi13_pow_step ι ζ hζ 4084 2798 2798 2441 11 11 p2_11 p2_11 (by decide +kernel)
  have p2_44 := phi13_pow_step ι ζ hζ 4084 2441 2441 587 22 22 p2_22 p2_22 (by decide +kernel)
  have p2_88 := phi13_pow_step ι ζ hζ 4084 587 587 3994 44 44 p2_44 p2_44 (by decide +kernel)
  have p2_89 := phi13_pow_step ι ζ hζ 4084 3994 4084 2992 88 1 p2_88 p2_1 (by decide +kernel)
  have p3_1 : (V 4085)^1=V 4085 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 4085 4085 4085 2116 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_4 := phi13_pow_step ι ζ hζ 4085 2116 2116 3567 2 2 p3_2 p3_2 (by decide +kernel)
  have p3_5 := phi13_pow_step ι ζ hζ 4085 3567 4085 594 4 1 p3_4 p3_1 (by decide +kernel)
  have p3_10 := phi13_pow_step ι ζ hζ 4085 594 594 3803 5 5 p3_5 p3_5 (by decide +kernel)
  have p3_11 := phi13_pow_step ι ζ hζ 4085 3803 4085 1023 10 1 p3_10 p3_1 (by decide +kernel)
  have p3_22 := phi13_pow_step ι ζ hζ 4085 1023 1023 2688 11 11 p3_11 p3_11 (by decide +kernel)
  have p3_44 := phi13_pow_step ι ζ hζ 4085 2688 2688 546 22 22 p3_22 p3_22 (by decide +kernel)
  have p3_88 := phi13_pow_step ι ζ hζ 4085 546 546 1060 44 44 p3_44 p3_44 (by decide +kernel)
  have p3_89 := phi13_pow_step ι ζ hζ 4085 1060 4085 2939 88 1 p3_88 p3_1 (by decide +kernel)
  have p4_1 : (V 3866)^1=V 3866 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 3866 3866 3866 1004 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_4 := phi13_pow_step ι ζ hζ 3866 1004 1004 2949 2 2 p4_2 p4_2 (by decide +kernel)
  have p4_5 := phi13_pow_step ι ζ hζ 3866 2949 3866 768 4 1 p4_4 p4_1 (by decide +kernel)
  have p4_10 := phi13_pow_step ι ζ hζ 3866 768 768 40 5 5 p4_5 p4_5 (by decide +kernel)
  have p4_11 := phi13_pow_step ι ζ hζ 3866 40 3866 1123 10 1 p4_10 p4_1 (by decide +kernel)
  have p4_22 := phi13_pow_step ι ζ hζ 3866 1123 1123 2938 11 11 p4_11 p4_11 (by decide +kernel)
  have p4_44 := phi13_pow_step ι ζ hζ 3866 2938 2938 2195 22 22 p4_22 p4_22 (by decide +kernel)
  have p4_88 := phi13_pow_step ι ζ hζ 3866 2195 2195 775 44 44 p4_44 p4_44 (by decide +kernel)
  have p4_89 := phi13_pow_step ι ζ hζ 3866 775 3866 974 88 1 p4_88 p4_1 (by decide +kernel)
  have p5_1 : (V 3867)^1=V 3867 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 3867 3867 3867 1005 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_4 := phi13_pow_step ι ζ hζ 3867 1005 1005 2948 2 2 p5_2 p5_2 (by decide +kernel)
  have p5_5 := phi13_pow_step ι ζ hζ 3867 2948 3867 1950 4 1 p5_4 p5_1 (by decide +kernel)
  have p5_10 := phi13_pow_step ι ζ hζ 3867 1950 1950 510 5 5 p5_5 p5_5 (by decide +kernel)
  have p5_11 := phi13_pow_step ι ζ hζ 3867 510 3867 1981 10 1 p5_10 p5_1 (by decide +kernel)
  have p5_22 := phi13_pow_step ι ζ hζ 3867 1981 1981 1531 11 11 p5_11 p5_11 (by decide +kernel)
  have p5_44 := phi13_pow_step ι ζ hζ 3867 1531 1531 2608 22 22 p5_22 p5_22 (by decide +kernel)
  have p5_88 := phi13_pow_step ι ζ hζ 3867 2608 2608 1824 44 44 p5_44 p5_44 (by decide +kernel)
  have p5_89 := phi13_pow_step ι ζ hζ 3867 1824 3867 773 88 1 p5_88 p5_1 (by decide +kernel)
  have a0 : V 3834+1=V 3835 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3834 1 3835 (by decide +kernel)
  have d0 : (V 3834+1)^89+(V 3834)^89=V 203 := by
    rw [a0]
    change (phi13WordVal ι ζ 3835)^89+(phi13WordVal ι ζ 3834)^89=phi13WordVal ι ζ 203
    rw [p1_89,p0_89]
    exact phi13_add_words ι ζ 3954 4025 203 (by decide +kernel)
  have d1 : (V 3835+1)^89+(V 3835)^89=V 203 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 4084+1=V 4085 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 4084 1 4085 (by decide +kernel)
  have d2 : (V 4084+1)^89+(V 4084)^89=V 203 := by
    rw [a2]
    change (phi13WordVal ι ζ 4085)^89+(phi13WordVal ι ζ 4084)^89=phi13WordVal ι ζ 203
    rw [p3_89,p2_89]
    exact phi13_add_words ι ζ 2939 2992 203 (by decide +kernel)
  have d3 : (V 4085+1)^89+(V 4085)^89=V 203 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 3866+1=V 3867 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3866 1 3867 (by decide +kernel)
  have d4 : (V 3866+1)^89+(V 3866)^89=V 203 := by
    rw [a4]
    change (phi13WordVal ι ζ 3867)^89+(phi13WordVal ι ζ 3866)^89=phi13WordVal ι ζ 203
    rw [p5_89,p4_89]
    exact phi13_add_words ι ζ 773 974 203 (by decide +kernel)
  have d5 : (V 3867+1)^89+(V 3867)^89=V 203 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 3834,V 3835,V 4084,V 4085,V 3866,V 3867]
  have hmem (i : Fin 6) : (f i+1)^89+(f i)^89=V 203 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 3835 3834 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 4084 3834 270 2673 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 4084 3835 271 1273 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 4085 3834 271 1273 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 4085 3835 270 2673 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 4085 4084 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 3866 3834 480 529 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 3866 3835 481 1752 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 3866 4084 238 2700 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 3866 4085 239 2605 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 3867 3834 481 1752 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 3867 3835 480 529 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 3867 4084 239 2605 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 3867 4085 238 2700 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 3867 3866 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 203,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

end

section

/- The canonical target is oeis-a401119, attributed there to @max-otc.
This module proves only the inverse-exponent baseline, not the classification. -/

theorem three_dvd_mersenne_of_even {n : ℕ} (hn : Even n) :
    3 ∣ 2 ^ n - 1 := by
  apply Nat.dvd_of_mod_eq_zero
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  have h := Nat.pow_sub_one_mod_pow_sub_one 2 2 n
  norm_num [hmod] at h
  exact h

theorem inverse_power {n : ℕ} (hn : 2 ≤ n) (x : GaloisField 2 n) :
    x ^ (2 ^ n - 2) = x⁻¹ := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hpos : 2 ^ n - 2 ≠ 0 := by omega
  by_cases hx : x = 0
  · rw [hx, zero_pow hpos, inv_zero]
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    simpa only [Nat.card_eq_fintype_card] using
      (GaloisField.card 2 n (by omega : n ≠ 0))
  have hpow : x ^ (2 ^ n - 1) = 1 := by
    simpa only [hcard] using FiniteField.pow_card_sub_one_eq_one x hx
  have hsucc : (2 ^ n - 2) + 1 = 2 ^ n - 1 := by omega
  have hmul : x ^ (2 ^ n - 2) * x = 1 := by
    rw [← pow_succ, hsucc]
    exact hpow
  calc
    x ^ (2 ^ n - 2) = (x ^ (2 ^ n - 2) * x) * x⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
    _ = x⁻¹ := by rw [hmul, one_mul]

variable {K : Type*} [Field K] [CharP K 2]

theorem add_one_ne_zero_of_ne_one {x : K} (hx : x ≠ 1) :
    x + 1 ≠ 0 := by
  intro h
  exact hx (CharTwo.add_eq_zero.mp h)

theorem inverse_derivative_eq {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (x + 1)⁻¹ + x⁻¹ = (x * (x + 1))⁻¹ := by
  have hxplus : x + 1 ≠ 0 := add_one_ne_zero_of_ne_one hx1
  have hp : x * (x + 1) ≠ 0 := mul_ne_zero hx0 hxplus
  have hmul : ((x + 1)⁻¹ + x⁻¹) * (x * (x + 1)) = 1 := by
    calc
      _ = ((x + 1)⁻¹ * (x + 1)) * x + (x⁻¹ * x) * (x + 1) := by ring
      _ = x + (x + 1) := by rw [inv_mul_cancel₀ hxplus, inv_mul_cancel₀ hx0]; ring
      _ = 1 := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  calc
    (x + 1)⁻¹ + x⁻¹ =
        (((x + 1)⁻¹ + x⁻¹) * (x * (x + 1))) * (x * (x + 1))⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hp, mul_one]
    _ = (x * (x + 1))⁻¹ := by rw [hmul, one_mul]

theorem inverse_derivative_same_pair {x z : K}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (h : (x + 1)⁻¹ + x⁻¹ = (z + 1)⁻¹ + z⁻¹) :
    x = z ∨ x = z + 1 := by
  rw [inverse_derivative_eq hx0 hx1, inverse_derivative_eq hz0 hz1] at h
  have hprod : x * (x + 1) = z * (z + 1) := by
    have hi := congrArg (fun y : K => y⁻¹) h
    simpa only [inv_inv] using hi
  have hfactor : (x - z) * (x + z + 1) = 0 := by
    calc
      _ = x * (x + 1) - z * (z + 1) := by ring
      _ = 0 := sub_eq_zero.mpr hprod
  rcases mul_eq_zero.mp hfactor with hleft | hright
  · exact Or.inl (sub_eq_zero.mp hleft)
  · apply Or.inr
    exact CharTwo.add_eq_zero.mp (by simpa only [add_assoc] using hright)

theorem inverse_fiber_ncard_le (b : K) :
    Set.ncard {x : K | (x + 1)⁻¹ + x⁻¹ = b} ≤ 4 := by
  classical
  by_cases hz : ∃ z : K, z ≠ 0 ∧ z ≠ 1 ∧ (z + 1)⁻¹ + z⁻¹ = b
  · obtain ⟨z, hz0, hz1, hzb⟩ := hz
    have hsub : {x : K | (x + 1)⁻¹ + x⁻¹ = b} ⊆ ({0, 1, z, z + 1} : Set K) := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hx1 : x = 1
      · simp [hx1]
      have hpair := inverse_derivative_same_pair hx0 hx1 hz0 hz1 (hx.trans hzb.symm)
      rcases hpair with rfl | rfl <;> simp
    have h0 := Set.ncard_insert_le (0 : K) ({1, z, z + 1} : Set K)
    have h1 := Set.ncard_insert_le (1 : K) ({z, z + 1} : Set K)
    have h2 := Set.ncard_insert_le z ({z + 1} : Set K)
    simp only [Set.ncard_singleton] at h2
    exact (Set.ncard_le_ncard hsub).trans (by omega)
  · have hsub : {x : K | (x + 1)⁻¹ + x⁻¹ = b} ⊆ ({0, 1} : Set K) := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hx1 : x = 1
      · simp [hx1]
      exact (hz ⟨x, hx0, hx1, hx⟩).elim
    calc
      _ ≤ ({0, 1} : Set K).ncard := Set.ncard_le_ncard hsub
      _ = 2 := Set.ncard_pair zero_ne_one
      _ ≤ 4 := by decide

theorem inverse_fiber_one_ncard_eq_four_of_cube_root [Finite K] {z : K}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz3 : z ^ 3 = 1) :
    Set.ncard {x : K | (x + 1)⁻¹ + x⁻¹ = 1} = 4 := by
  classical
  have hquad : z ^ 2 + z + 1 = 0 := by
    have hfactor : (z - 1) * (z ^ 2 + z + 1) = 0 := by
      calc
        _ = z ^ 3 - 1 := by ring
        _ = 0 := by rw [hz3, sub_self]
    exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hz1)
  have hprod : z * (z + 1) = 1 := by
    calc
      _ = z ^ 2 + z := by ring
      _ = 1 := CharTwo.add_eq_zero.mp hquad
  have hDz : (z + 1)⁻¹ + z⁻¹ = 1 := by
    rw [inverse_derivative_eq hz0 hz1, hprod, inv_one]
  have hDplus : ((z + 1) + 1)⁻¹ + (z + 1)⁻¹ = 1 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hDz
  have hzplus0 : z + 1 ≠ 0 := add_one_ne_zero_of_ne_one hz1
  have hzplus1 : z + 1 ≠ 1 := by
    intro h
    apply hz0
    exact add_right_cancel (h.trans (zero_add (1 : K)).symm)
  have hzplusz : z ≠ z + 1 := by
    intro h
    have hh : (0 : K) = 1 := add_left_cancel ((add_zero z).trans h)
    exact zero_ne_one hh
  have hcard : ({0, 1, z, z + 1} : Set K).ncard = 4 := by
    have h0 : (0 : K) ∉ ({1, z, z + 1} : Set K) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨zero_ne_one, hz0.symm, hzplus0.symm⟩
    have h1 : (1 : K) ∉ ({z, z + 1} : Set K) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hz1.symm, hzplus1.symm⟩
    rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
      Set.ncard_pair hzplusz]
  have hsub : ({0, 1, z, z + 1} : Set K) ⊆
      {x : K | (x + 1)⁻¹ + x⁻¹ = 1} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    · simp [CharTwo.add_self_eq_zero]
    · exact hDz
    · exact hDplus
  apply le_antisymm (inverse_fiber_ncard_le 1)
  rw [← hcard]
  exact Set.ncard_le_ncard hsub

theorem exists_nontrivial_cube_root {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ∃ z : GaloisField 2 n, z ≠ 0 ∧ z ≠ 1 ∧ z ^ 3 = 1 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdiv : 3 ∣ Nat.card (GaloisField 2 n)ˣ := by
    rw [Nat.card_units, GaloisField.card 2 n (by omega : n ≠ 0)]
    exact three_dvd_mersenne_of_even heven
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField 2 n)ˣ) 3 hdiv
  refine ⟨(u : GaloisField 2 n), u.ne_zero, ?_, ?_⟩
  · intro h
    have hu1 : u = 1 := Units.ext h
    simp [hu1] at hu
  · have hu3 : u ^ 3 = 1 := by rw [← hu, pow_orderOf_eq_one]
    have h := congrArg (fun v : (GaloisField 2 n)ˣ => (v : GaloisField 2 n)) hu3
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h

theorem inverse_power_fiber_ncard_le {n : ℕ} (hn : 2 ≤ n) (b : GaloisField 2 n) :
    Set.ncard {x : GaloisField 2 n | (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = b} ≤ 4 := by
  simp_rw [inverse_power hn]
  exact inverse_fiber_ncard_le b

theorem inverse_power_fiber_one_ncard {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    Set.ncard {x : GaloisField 2 n | (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = 1} = 4 := by
  simp_rw [inverse_power hn]
  obtain ⟨z, hz0, hz1, hz3⟩ := exists_nontrivial_cube_root hn heven
  exact inverse_fiber_one_ncard_eq_four_of_cube_root hz0 hz1 hz3

theorem diffUnif_inverse {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    OMA.S_oeis_a401119.diffUnif n (2 ^ n - 2) = 4 := by
  rw [diffUnif_eq_normalized]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨Set.ncard {x : GaloisField 2 n |
        (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = 0}, 0, rfl⟩
    · rintro m ⟨b, rfl⟩
      exact inverse_power_fiber_ncard_le hn b
  · apply le_csSup
    · refine ⟨4, ?_⟩
      rintro m ⟨b, rfl⟩
      exact inverse_power_fiber_ncard_le hn b
    · exact ⟨1, (inverse_power_fiber_one_ncard hn heven).symm⟩

end

section

/- Bracken-Leander derivative, following the four-conjugate identities in
Kim, Mesnager and Kim, arXiv:2305.12645, equations (1)-(4). -/

variable {K : Type*} [Field K] [CharP K 2]

def blPoly (x y z : K) : K := x * y + x * z + y * z + x + y + z + 1

def blDerivative (s : K →+* K) (x : K) : K := blPoly x (s x) (s (s x))

def blSlope (s : K →+* K) (x : K) : K := x + s x

def blTrace (s : K →+* K) (b : K) : K := b + s b + s (s b) + s (s (s b))

omit [CharP K 2] in
theorem blPoly_map (s : K →+* K) (x y z : K) :
    s (blPoly x y z) = blPoly (s x) (s y) (s z) := by
  simp only [blPoly, map_add, map_mul, map_one]

theorem blPoly_pair (x y z w : K) :
    blPoly y z w + blPoly z w x = (x + y) * (z + w) + (x + y) := by
  calc
    _ = ((x + y) * (z + w) + (x + y)) +
        (z * w + z * w) + (z + z) + (w + w) + (1 + 1) := by
      unfold blPoly
      ring
    _ = _ := by
      simp only [CharTwo.add_self_eq_zero, add_zero]

theorem blPoly_trace (x y z w : K) :
    blPoly x y z + blPoly y z w + blPoly z w x + blPoly w x y =
      (x + y) + (z + w) := by
  calc
    _ = (blPoly y z w + blPoly z w x) + (blPoly w x y + blPoly x y z) := by abel
    _ = ((x + y) * (z + w) + (x + y)) + ((z + w) * (x + y) + (z + w)) := by
      rw [blPoly_pair, blPoly_pair]
    _ = ((x + y) + (z + w)) +
        ((x + y) * (z + w) + (x + y) * (z + w)) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

theorem blSlope_quadratic (s : K →+* K) (hperiod : ∀ x : K, s (s (s (s x))) = x)
    (x b : K) (hx : blDerivative s x = b) :
    (blSlope s x) ^ 2 + (blTrace s b + 1) * blSlope s x = s b + s (s b) := by
  let A := x + s x
  let C := s (s x) + s (s (s x))
  have h0 : b = blPoly x (s x) (s (s x)) := hx.symm
  have h1 : s b = blPoly (s x) (s (s x)) (s (s (s x))) := by
    rw [h0, blPoly_map]
  have h2 : s (s b) = blPoly (s (s x)) (s (s (s x))) x := by
    rw [h1, blPoly_map, hperiod]
  have h3 : s (s (s b)) = blPoly (s (s (s x))) x (s x) := by
    rw [h2, blPoly_map, hperiod]
  have htrace : blTrace s b = A + C := by
    unfold blTrace
    rw [h3, h2, h1, h0]
    exact blPoly_trace x (s x) (s (s x)) (s (s (s x)))
  have hpair : s b + s (s b) = A * C + A := by
    rw [h2, h1]
    exact blPoly_pair x (s x) (s (s x)) (s (s (s x)))
  change A ^ 2 + (blTrace s b + 1) * A = _
  rw [htrace, hpair]
  calc
    _ = (A ^ 2 + A ^ 2) + (A * C + A) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]

theorem blPoly_translate_fixed (x y z u : K) :
    blPoly (x + u) (y + u) (z + u) = blPoly x y z + u ^ 2 + u := by
  calc
    _ = (blPoly x y z + u ^ 2 + u) +
        ((x + y + z) * u + (x + y + z) * u) +
        (u ^ 2 + u ^ 2) + (u + u) := by
      unfold blPoly
      ring
    _ = _ := by simp only [CharTwo.add_self_eq_zero, add_zero]

theorem bl_translate_fixed (s : K →+* K) (x u : K) (hu : s u = u) :
    blDerivative s (x + u) = blDerivative s x + u ^ 2 + u := by
  unfold blDerivative
  simp only [map_add, hu]
  exact blPoly_translate_fixed x (s x) (s (s x)) u

theorem bl_same_slope_pair (s : K →+* K) (x y : K)
    (he : blDerivative s x = blDerivative s y) (hs : blSlope s x = blSlope s y) :
    x = y ∨ x = y + 1 := by
  let u := x - y
  have hu : s u = u := by
    change s (x - y) = x - y
    rw [map_sub]
    unfold blSlope at hs
    rw [← CharTwo.neg_eq (s x), ← CharTwo.neg_eq (s y)] at hs
    linear_combination -hs
  have hxy : y + u = x := by dsimp [u]; ring
  have h := bl_translate_fixed s y u hu
  rw [hxy, he] at h
  have hz : u * (u + 1) = 0 := by
    linear_combination -h
  rcases mul_eq_zero.mp hz with hzero | hone
  · left
    rw [hzero, add_zero] at hxy
    exact hxy.symm
  · right
    have h1 : u = 1 := CharTwo.add_eq_zero.mp hone
    rw [h1] at hxy
    exact hxy.symm

theorem bl_equal_quadratic_cases (A B t : K)
    (h : A ^ 2 + t * A = B ^ 2 + t * B) :
    A = B ∨ A = B + t := by
  have hz : (A - B) * (A + B + t) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hz with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (CharTwo.add_eq_zero.mp (by simpa only [add_assoc] using h2))

theorem bl_slope_cases (s : K →+* K) (hp : ∀ x : K, s (s (s (s x))) = x)
    (x z b : K) (hx : blDerivative s x = b) (hz : blDerivative s z = b) :
    blSlope s x = blSlope s z ∨
      blSlope s x = blSlope s z + (blTrace s b + 1) := by
  apply bl_equal_quadratic_cases
  exact (blSlope_quadratic s hp x b hx).trans (blSlope_quadratic s hp z b hz).symm

theorem bl_fiber_ncard_le_four [Finite K] (s : K →+* K)
    (hp : ∀ x : K, s (s (s (s x))) = x) (b : K) :
    Set.ncard {x : K | blDerivative s x = b} ≤ 4 := by
  classical
  by_cases hfirst : ∃ z : K, blDerivative s z = b
  · obtain ⟨z, hz⟩ := hfirst
    by_cases hsecond : ∃ y : K, blDerivative s y = b ∧ blSlope s y ≠ blSlope s z
    · obtain ⟨y, hy, hdiff⟩ := hsecond
      have hys := (bl_slope_cases s hp y z b hy hz).resolve_left hdiff
      have hsub : {x : K | blDerivative s x = b} ⊆ ({z, z + 1, y, y + 1} : Set K) := by
        intro x hx
        change blDerivative s x = b at hx
        by_cases hxz : blSlope s x = blSlope s z
        · rcases bl_same_slope_pair s x z (hx.trans hz.symm) hxz with h | h <;> simp [h]
        · have hxs := (bl_slope_cases s hp x z b hx hz).resolve_left hxz
          rcases bl_same_slope_pair s x y (hx.trans hy.symm) (hxs.trans hys.symm) with h | h <;> simp [h]
      have h0 := Set.ncard_insert_le z ({z + 1, y, y + 1} : Set K)
      have h1 := Set.ncard_insert_le (z + 1) ({y, y + 1} : Set K)
      have h2 := Set.ncard_insert_le y ({y + 1} : Set K)
      simp only [Set.ncard_singleton] at h2
      exact (Set.ncard_le_ncard hsub).trans (by omega)
    · have hsub : {x : K | blDerivative s x = b} ⊆ ({z, z + 1} : Set K) := by
        intro x hx
        change blDerivative s x = b at hx
        have hs : blSlope s x = blSlope s z := by
          by_contra h
          exact hsecond ⟨x, hx, h⟩
        rcases bl_same_slope_pair s x z (hx.trans hz.symm) hs with h | h <;> simp [h]
      have hcard := Set.ncard_insert_le z ({z + 1} : Set K)
      simp only [Set.ncard_singleton] at hcard
      exact (Set.ncard_le_ncard hsub).trans (by omega)
  · have hempty : {x : K | blDerivative s x = b} = ∅ := by
      ext x
      change blDerivative s x = b ↔ False
      exact ⟨fun h => hfirst ⟨x, h⟩, False.elim⟩
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _

def blExponent (k : ℕ) : ℕ := 2 ^ (2 * k) + 2 ^ k + 1

theorem bl_power_product (k : ℕ) (x : K) :
    x ^ blExponent k = iterateFrobenius K 2 k (iterateFrobenius K 2 k x) *
      iterateFrobenius K 2 k x * x := by
  have h : iterateFrobenius K 2 k (iterateFrobenius K 2 k x) = x ^ (2 ^ (2 * k)) := by
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, ← two_mul]
  rw [blExponent, pow_succ, pow_add, h, iterateFrobenius_def]

theorem bl_normalized_derivative (k : ℕ) (x : K) :
    (x + 1) ^ blExponent k + x ^ blExponent k =
      blDerivative (iterateFrobenius K 2 k) x := by
  let s := iterateFrobenius K 2 k
  rw [bl_power_product, bl_power_product]
  change s (s (x + 1)) * s (x + 1) * (x + 1) + s (s x) * s x * x =
      blPoly x (s x) (s (s x))
  simp only [map_add, map_one]
  calc
    _ = blPoly x (s x) (s (s x)) + (s (s x) * s x * x + s (s x) * s x * x) := by
      unfold blPoly
      ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

theorem bl_frobenius_period {k : ℕ} (hk : 0 < k) (x : GaloisField 2 (4 * k)) :
    let s := iterateFrobenius (GaloisField 2 (4 * k)) 2 k
    s (s (s (s x))) = x := by
  classical
  let : Fintype (GaloisField 2 (4 * k)) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 (4 * k)) = 2 ^ (4 * k) := by
    simpa only [Nat.card_eq_fintype_card] using GaloisField.card 2 (4 * k) (by omega)
  calc
    _ = iterateFrobenius (GaloisField 2 (4 * k)) 2 (k + (k + (k + k))) x := by
      simp only [iterateFrobenius_add_apply]
    _ = iterateFrobenius (GaloisField 2 (4 * k)) 2 (4 * k) x := by rw [show k + (k + (k + k)) = 4 * k by omega]
    _ = x := by
      rw [iterateFrobenius_def, ← hcard]
      exact FiniteField.pow_card x

theorem diffUnif_bl_le_four {k : ℕ} (hk : 0 < k) :
    OMA.S_oeis_a401119.diffUnif (4 * k) (blExponent k) ≤ 4 := by
  rw [diffUnif_eq_normalized]
  apply csSup_le
  · exact ⟨(differenceFiber (blExponent k) (1 : GaloisField 2 (4 * k)) 0).ncard, 0, rfl⟩
  · rintro m ⟨b, rfl⟩
    simp_rw [bl_normalized_derivative]
    exact bl_fiber_ncard_le_four _ (bl_frobenius_period hk) b

open OMA.S_oeis_a401119

theorem bl_residue_period (k : ℕ) :
    blExponent (k + 4) % 15 = blExponent k % 15 := by
  unfold blExponent
  rw [show 2 * (k + 4) = 2 * k + 8 by omega, pow_add, pow_add (2 : ℕ) k 4]
  norm_num
  omega

theorem bl_residue_odd (k : ℕ) (hk : Odd k) :
    blExponent k % 15 = 7 ∨ blExponent k % 15 = 13 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k < 4
    · interval_cases k <;> norm_num [blExponent, Nat.odd_iff] at *
    · have heq : k - 4 + 4 = k := by omega
      have hpar := Nat.odd_iff.mp hk
      have ho : Odd (k - 4) := Nat.odd_iff.mpr (by omega)
      have hp := bl_residue_period (k - 4)
      rw [heq] at hp
      rw [hp]
      exact ih (k - 4) (by omega) ho

theorem diffUnif_four_seven : diffUnif 4 7 = 4 := by
  have hi : diffUnif 4 14 = 4 := diffUnif_inverse (n := 4) (by decide) (by decide)
  exact (diffUnif_shift_mod 4 14 3 (by decide) (by decide) (by decide)).trans hi

theorem diffUnif_four_thirteen : diffUnif 4 13 = 4 := by
  have hi : diffUnif 4 14 = 4 := diffUnif_inverse (n := 4) (by decide) (by decide)
  exact (diffUnif_shift_mod 4 14 1 (by decide) (by decide) (by decide)).trans hi

theorem diffUnif_bl_eq_four {k : ℕ} (hk : 0 < k) (ho : Odd k) :
    diffUnif (4 * k) (blExponent k) = 4 := by
  have hd : blExponent k ≠ 0 := Nat.succ_ne_zero (2 ^ (2 * k) + 2 ^ k)
  have hr : blExponent k % (2 ^ 4 - 1) ≠ 0 := by
    change blExponent k % 15 ≠ 0
    rcases bl_residue_odd k ho with h | h <;> omega
  have h := diffUnif_subfield_mod_le (t := 4) (n := 4 * k)
    (by decide) (by omega) (dvd_mul_right 4 k) (blExponent k) hd hr
  change diffUnif 4 (blExponent k % 15) ≤ diffUnif (4 * k) (blExponent k) at h
  apply le_antisymm (diffUnif_bl_le_four hk)
  rcases bl_residue_odd k ho with hres | hres
  · rwa [hres, diffUnif_four_seven] at h
  · rwa [hres, diffUnif_four_thirteen] at h

theorem two_pow_odd_mod_three (k : ℕ) (hk : Odd k) : 2 ^ k % 3 = 2 := by
  obtain ⟨j, rfl⟩ := hk
  have h4 : Nat.ModEq 3 4 1 := by decide
  have hpow := h4.pow j
  have htwo : Nat.ModEq 3 (4 ^ j * 2) (1 ^ j * 2) := hpow.mul_right 2
  simpa only [pow_succ, pow_mul, Nat.reducePow, one_pow, one_mul, Nat.ModEq,
    Nat.reduceMod] using htwo

theorem bl_exponent_gcd {k : ℕ} (hk : Odd k) :
    Nat.gcd (blExponent k) (2 ^ (4 * k) - 1) = 1 := by
  let q := 2 ^ k
  have hq : 0 < q := pow_pos (by decide : 0 < 2) k
  have hd : blExponent k = q ^ 2 + q + 1 := by
    unfold blExponent
    rw [Nat.mul_comm 2 k, pow_mul]
  apply Nat.gcd_eq_one_iff.mpr
  intro c hcD hcM
  have hfactor : (q - 1) * (q ^ 2 + q + 1) = q ^ 3 - 1 := by
    have hq1 : q - 1 + 1 = q := by omega
    have h3p : 0 < q ^ 3 := pow_pos hq 3
    have h3 : q ^ 3 - 1 + 1 = q ^ 3 := by omega
    nlinarith
  have hc3 : c ∣ q ^ 3 - 1 := by
    rw [← hfactor]
    exact dvd_mul_of_dvd_right (hd ▸ hcD) _
  have hcQ : c ∣ q - 1 := by
    have hh := Nat.dvd_gcd hcM hc3
    change c ∣ Nat.gcd (2 ^ (4 * k) - 1) ((2 ^ k) ^ 3 - 1) at hh
    rw [← pow_mul, Nat.pow_sub_one_gcd_pow_sub_one] at hh
    rw [Nat.mul_comm 4 k, Nat.gcd_mul_left] at hh
    norm_num at hh
    exact hh
  have hprod : (q - 1) * (q + 2) + 3 = q ^ 2 + q + 1 := by
    have hq1 : q - 1 + 1 = q := by omega
    nlinarith
  have hdiff : (q ^ 2 + q + 1) - (q - 1) * (q + 2) = 3 := by omega
  have hcThree : c ∣ 3 := by
    rw [← hdiff]
    exact Nat.dvd_sub (hd ▸ hcD) (dvd_mul_of_dvd_left hcQ _)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hcThree with h | h
  · exact h
  · subst c
    have hmod : q % 3 = 2 := two_pow_odd_mod_three k hk
    have hzero := Nat.mod_eq_zero_of_dvd hcQ
    omega

theorem bl_exponent_mem_Icc {k : ℕ} (hk : 0 < k) :
    blExponent k ∈ Finset.Icc 1 (2 ^ (4 * k) - 2) := by
  let q := 2 ^ k
  have hq : 2 ≤ q := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have hd : blExponent k = q ^ 2 + q + 1 := by
    unfold blExponent
    rw [Nat.mul_comm 2 k, pow_mul]
  have h4 : 2 ^ (4 * k) = q ^ 4 := by
    rw [Nat.mul_comm 4 k, pow_mul]
  have hp : q ^ 2 + q + 3 ≤ q ^ 4 := by
    nlinarith [Nat.mul_le_mul_left (q ^ 2) hq,
      Nat.mul_le_mul_left (q ^ 3) hq, Nat.mul_le_mul_left q hq]
  rw [hd, h4]
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

end

end MathFleet.W23.A401119
