import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Coefficientwise order and the exact top-block gain identity for MO 121687. -/
namespace MO121687.Full
open Finset MvPolynomial
abbrev Poly (σ : Type*) := MvPolynomial σ ℚ

/-- Pointwise comparison of rational coefficients in independent increments. -/
def Below {σ : Type*} (p q : Poly σ) : Prop := ∀ m, p.coeff m ≤ q.coeff m
def Positive {σ : Type*} (p : Poly σ) : Prop := ∀ m, 0 ≤ p.coeff m

namespace Positive
variable {σ : Type*} {p q : Poly σ}

theorem zero : Positive (0 : Poly σ) := by intro m; simp
theorem one : Positive (1 : Poly σ) := by classical intro m; simp [coeff_one]; split <;> norm_num
theorem const {c : ℚ} (h : 0 ≤ c) : Positive (C c : Poly σ) := by
  classical
  intro m
  rw [coeff_C]
  split <;> simp_all
theorem var (i : σ) : Positive (X i : Poly σ) := by
  classical
  intro m
  rw [coeff_X]
  split <;> norm_num
theorem add (hp : Positive p) (hq : Positive q) : Positive (p+q) := by
  intro m
  rw [coeff_add]
  exact add_nonneg (hp m) (hq m)
theorem mul (hp : Positive p) (hq : Positive q) : Positive (p*q) := by
  classical
  intro m
  rw [coeff_mul]
  exact sum_nonneg fun j _ => mul_nonneg (hp _) (hq _)
theorem pow (hp : Positive p) (n : ℕ) : Positive (p^n) := by
  induction n with
  | zero => simpa using (one (σ := σ))
  | succ n ih => rw [pow_succ]; exact ih.mul hp
theorem sum {ι : Type*} (s : Finset ι) (f : ι → Poly σ) (h : ∀ i ∈ s, Positive (f i)) :
    Positive (∑ i ∈ s, f i) := by
  intro m
  rw [coeff_sum]
  exact sum_nonneg fun i hi => h i hi m
theorem prod {ι : Type*} (s : Finset ι) (f : ι → Poly σ) (h : ∀ i ∈ s, Positive (f i)) :
    Positive (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (σ := σ))
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))
theorem subst {τ : Type*} (hp : Positive p) (f : σ → Poly τ) (hf : ∀ i, Positive (f i)) :
    Positive (aeval f p) := by
  classical
  rw [p.as_sum, map_sum]
  apply sum
  intro d _
  rw [aeval_monomial]
  apply mul (const (hp d))
  unfold Finsupp.prod
  exact prod _ _ (fun i _ => (hf i).pow _)
end Positive

theorem below_iff {σ : Type*} (p q : Poly σ) : Below p q ↔ Positive (q-p) := by
  simp only [Below,Positive,coeff_sub,sub_nonneg]

theorem Below.mul_right {σ : Type*} {p q z : Poly σ} (h : Below p q) (hz : Positive z) :
    Below (p*z) (q*z) := by
  rw [below_iff,← sub_mul]
  exact ((below_iff _ _).mp h).mul hz

theorem Below.subst {σ τ : Type*} {p q : Poly σ} (h : Below p q) (f : σ → Poly τ)
    (hf : ∀ i, Positive (f i)) : Below (aeval f p) (aeval f q) := by
  rw [below_iff,←map_sub]
  exact ((below_iff _ _).mp h).subst f hf

/-- The local coefficient at degree d for a conditional law of the number
of slots assigned to the predecessor. -/
def gain {τ : Type*} (T : Finset τ) (law : τ → ℚ) (slots : τ → ℕ)
    (p : ℚ) (L d : ℕ) : ℚ :=
  (L.choose d : ℚ)*p^d - ∑ j ∈ T, law j*((L-slots j).choose d : ℚ)

private theorem expand_slots {σ : Type*} (a z : Poly σ) (p : ℚ)
    {c L D : ℕ} (hc : c ≤ L) (hL : L ≤ D) :
    a^c * (a + C p * z)^(L-c) = ∑ d ∈ range (D+1),
      C (((L-c).choose d:ℚ)*p^d) * a^(L-d) * z^d := by
  classical
  rw [add_comm a, add_pow, mul_sum]
  calc
    _ = ∑ d ∈ range (L-c+1), C (((L-c).choose d:ℚ)*p^d) * a^(L-d) * z^d := by
      apply sum_congr rfl
      intro d hd
      have h : c+(L-c-d) = L-d := by have := mem_range_succ_iff.mp hd; omega
      rw [← h, pow_add]
      simp only [mul_pow,map_mul,map_natCast,map_pow]
      ring
    _ = _ := by
      apply sum_subset (range_mono (by omega))
      intro d hd hnot
      have h : L-c < d := by simpa using hnot
      simp [Nat.choose_eq_zero_of_lt h]

/-- Including zero-weight unrealizable slots handles boundary Bernoulli atoms
without truncating the internal law. -/
theorem local_gain_identity {σ τ : Type*} (T : Finset τ) (law : τ → ℚ) (slots : τ → ℕ)
    (a z : Poly σ) (p : ℚ) {L D : ℕ} (hL : L ≤ D)
    (hslots : ∀ j ∈ T, slots j ≤ L ∨ law j = 0) :
    (a+C p*z)^L - ∑ j ∈ T, C (law j)*a^(slots j)*(a+z)^(L-slots j) =
      ∑ d ∈ range (D+1), C (gain T law slots p L d)*a^(L-d)*z^d := by
  have hnew := expand_slots a z p (c:=0) (Nat.zero_le L) hL
  simp only [pow_zero,one_mul,Nat.sub_zero] at hnew
  have hold (j : τ) (hj : j ∈ T) :
      C (law j)*a^(slots j)*(a+z)^(L-slots j) = ∑ d ∈ range (D+1),
        C (law j*((L-slots j).choose d : ℚ))*a^(L-d)*z^d := by
    rcases hslots j hj with hc | hz
    · have h := expand_slots a z 1 hc hL
      simp only [map_one,one_mul,one_pow,mul_one] at h
      rw [mul_assoc, h, mul_sum]
      apply sum_congr rfl
      intro d _
      rw [map_mul]
      ring
    · simp [hz]
  rw [hnew,sum_congr rfl hold,Finset.sum_comm (s:=T),← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  simp only [gain,map_sub,map_sum,map_mul]
  rw [sub_mul,sub_mul,Finset.sum_mul,Finset.sum_mul]

/-- The complete top gain with a finite grid of internal counts, arbitrary
rational grid weights, and arbitrary exterior polynomials. -/
theorem grouped_gain_identity {σ ι τ : Type*} (S : Finset ι) (T : Finset τ)
    (w : ι → ℚ) (ext : ι → Poly σ) (slots : ι → τ → ℕ) (law : ι → τ → ℚ)
    (a z : Poly σ) (p : ℚ) (L : ι → ℕ) (D : ℕ)
    (hL : ∀ i ∈ S, L i ≤ D)
    (hc : ∀ i ∈ S, ∀ j ∈ T, slots i j ≤ L i ∨ law i j = 0) :
    (∑ i ∈ S, C (w i)*ext i*((a+C p*z)^(L i) -
      ∑ j ∈ T, C (law i j)*a^(slots i j)*(a+z)^(L i-slots i j))) =
    ∑ d ∈ range (D+1),
      (∑ i ∈ S, C (w i * gain T (law i) (slots i) p (L i) d)*(ext i*a^(L i-d)))*z^d := by
  calc
    _ = ∑ i ∈ S, ∑ d ∈ range (D+1),
        C (w i * gain T (law i) (slots i) p (L i) d)*(ext i*a^(L i-d))*z^d := by
      apply sum_congr rfl
      intro i hi
      rw [local_gain_identity T (law i) (slots i) a z p (hL i hi) (hc i hi),mul_sum]
      apply sum_congr rfl
      intro d _
      rw [map_mul]
      ring
    _ = _ := by rw [sum_comm]; simp only [sum_mul]

#print axioms grouped_gain_identity
#print axioms Below.subst
end MO121687.Full
