import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section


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

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MvPolynomial

/-- Sum over k distinct positions, retaining multiplicities of equal input values. -/
def elem {A : Type*} [CommSemiring A] : List A → ℕ → A
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | x::xs, k+1 => elem xs (k+1)+x*elem xs k

@[simp] theorem elem_zero {A : Type*} [CommSemiring A] (xs : List A) : elem xs 0 = 1 := by
  cases xs <;> rfl

theorem elem_replicate {A : Type*} [CommSemiring A] (x : A) (h k : ℕ) :
    elem (List.replicate h x) k = (h.choose k:A)*x^k := by
  induction h generalizing k with
  | zero => cases k <;> simp [elem]
  | succ h ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.replicate_succ,elem,ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

noncomputable def selector {A : Type*} [CommSemiring A] (xs : List A) : Polynomial A :=
  (xs.map (fun x => 1+Polynomial.C x*Polynomial.X)).prod

theorem selector_coeff {A : Type*} [CommSemiring A] (xs : List A) (k : ℕ) :
    (selector xs).coeff k = elem xs k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [selector,elem,Polynomial.coeff_one]
  | cons x xs ih =>
    have h : selector (x::xs) = selector xs + Polynomial.C x*(Polynomial.X*selector xs) := by
      simp [selector, add_mul, mul_assoc]
    cases k with
    | zero => simp [h,ih]
    | succ k => simp [h,ih,elem]

/-- Separate selected positions in the top block from those in the exterior. -/
theorem elem_append {A : Type*} [CommSemiring A] (xs ys : List A) (k : ℕ) :
    elem (xs++ys) k = ∑ j ∈ range (k+1), elem xs (k-j)*elem ys j := by
  have h : selector (xs++ys) = selector ys * selector xs := by
    simp only [selector,List.map_append,List.prod_append]
    exact mul_comm _ _
  rw [←selector_coeff,h,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro j _
  simp [selector_coeff,mul_comm]

/-- The recursive elementary sum is exactly the uniform-subset numerator. -/
theorem elem_ofFn {A : Type*} [CommSemiring A] {n : ℕ} (x : Fin n → A) (k : ℕ) :
    elem (List.ofFn x) k = ∑ t ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ t, x i := by
  classical
  have h : selector (List.ofFn x) = ∏ i, (1+Polynomial.C (x i)*Polynomial.X) := by
    simp [selector, List.map_ofFn, List.prod_ofFn]
  rw [←selector_coeff,h,prod_one_add,Polynomial.finsetSum_coeff]
  have hh (t : Finset (Fin n)) :
      (∏ i ∈ t, (Polynomial.C (x i)*Polynomial.X)).coeff k =
      if t.card=k then ∏ i ∈ t,x i else 0 := by
    rw [Finset.prod_mul_distrib,←map_prod,prod_const,Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm]
  simp_rw [hh]
  rw [←sum_filter]
  congr 1
  ext s
  simp

theorem elem_positive {σ : Type*} (xs : List (Poly σ)) (h : ∀ x ∈ xs, Positive x) (k : ℕ) :
    Positive (elem xs k) := by
  induction xs generalizing k with
  | nil => cases k <;> simp [elem,Positive.one,Positive.zero]
  | cons x xs ih =>
    cases k with
    | zero => simp [Positive.one]
    | succ k =>
      simp only [elem]
      exact (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) _).add
        ((h x (List.mem_cons_self ..)).mul (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) _))

/-- Deleting a uniformly selected element is coefficientwise beneficial
when each exterior input is below a. This unnormalized version also works
at both boundary degrees, without division by a binomial coefficient. -/
theorem deletion_defect {σ : Type*} (a : Poly σ) (xs : List (Poly σ))
    (hpos : ∀ x ∈ xs, Positive x) (hmax : ∀ x ∈ xs, Below x a) (k : ℕ) :
    Positive (C ((xs.length:ℚ)-k)*a*elem xs k - C ((k:ℚ)+1)*elem xs (k+1)) := by
  induction xs generalizing k with
  | nil => cases k <;> simp [elem,Positive.zero]
  | cons x xs ih =>
    have hx := hpos x (List.mem_cons_self ..)
    have hp := fun y hy => hpos y (List.mem_cons_of_mem x hy)
    have hb := fun y hy => hmax y (List.mem_cons_of_mem x hy)
    have hd := (below_iff _ _).mp (hmax x (List.mem_cons_self ..))
    cases k with
    | zero =>
      have hh := (ih hp hb 0).add hd
      convert hh using 1
      simp [elem,map_add]
      ring
    | succ k =>
      have hh := ((ih hp hb (k+1)).add (hx.mul (ih hp hb k))).add
        (hd.mul (elem_positive xs hp (k+1)))
      convert hh using 1
      simp only [List.length_cons,Nat.cast_add_one,elem,map_sub,map_add,map_one]
      ring

noncomputable def elemMean {σ : Type*} (xs : List (Poly σ)) (k : ℕ) : Poly σ :=
  C (1/(xs.length.choose k:ℚ))*elem xs k

theorem elemMean_positive {σ : Type*} (xs : List (Poly σ)) (hp : ∀ x ∈ xs, Positive x) (k : ℕ) :
    Positive (elemMean xs k) :=
  (Positive.const (by positivity)).mul (elem_positive xs hp k)

/-- Mean elementary products with one more exterior selection are at most
the previous mean times a. This is the top-block monotonicity step. -/
theorem elemMean_delete {σ : Type*} (a : Poly σ) (xs : List (Poly σ))
    (hp : ∀ x ∈ xs, Positive x) (hb : ∀ x ∈ xs, Below x a) {k : ℕ} (hk : k < xs.length) :
    Below (elemMean xs (k+1)) (a*elemMean xs k) := by
  let n := xs.length
  have hnext : (n.choose (k+1):ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hcur : (n.choose k:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_of_lt hk)).ne'
  have hn : (n.choose (k+1):ℚ)*((k:ℚ)+1) = (n.choose k:ℚ)*((n:ℚ)-k) := by
    have h := Nat.choose_succ_right_eq n k
    rw [← Nat.cast_sub (show k ≤ n from hk.le)]
    exact_mod_cast h
  let c : ℚ := 1/((n.choose (k+1):ℚ)*((k:ℚ)+1))
  have h₁ : c*((n:ℚ)-k) = 1/(n.choose k:ℚ) := by
    dsimp [c]
    field_simp
    linarith
  have h₂ : c*((k:ℚ)+1) = 1/(n.choose (k+1):ℚ) := by
    dsimp [c]
    field_simp
  have hh := (Positive.const (σ:=σ) (c:=c) (by dsimp [c]; positivity)).mul (deletion_defect a xs hp hb k)
  rw [below_iff]
  convert hh using 1
  unfold elemMean
  change a*(C (1/(n.choose k:ℚ))*_) - C (1/(n.choose (k+1):ℚ))*_ =
    C c*(C ((n:ℚ)-k)*a*_ - C ((k:ℚ)+1)*_)
  rw [← h₁,← h₂,map_mul,map_mul]
  ring

end MO121687.Full

end

section


/-! Discrete put decomposition and coefficientwise two-put sufficient criterion
for the top-block operation in MO 121687. The signed law is a finite list of
weighted atoms; no positivity assumption is made on its individual masses. -/

namespace MO121687.TopHinge

open Finset

private theorem hockey (a k : ℕ) :
    ∑ j ∈ range a, j.choose k = a.choose (k+1) := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, ih, Nat.choose_succ_succ']; omega

private theorem choose_calls (M a k : ℕ) (ha : a ≤ M) :
    ∑ j ∈ range M, j.choose k * (a - (j+1)) = a.choose (k+2) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have inc (j : ℕ) : a+1-(j+1) = a-(j+1) + (if j<a then 1 else 0) := by
      split <;> omega
    simp_rw [inc, Nat.mul_add, mul_ite, mul_one, mul_zero]
    rw [sum_add_distrib, ih (by omega)]
    have cut : (∑ j ∈ range M, if j<a then j.choose k else 0) = ∑ j ∈ range a, j.choose k := by
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [cut, hockey]
    exact (Nat.add_comm _ _).trans (Nat.choose_succ_succ' a (k+1)).symm

/-- Second-difference weight with explicit zero extension. This extension is
needed at k=0, where a truncated natural subtraction alone would give one. -/
def hingeWeight (L k j : ℕ) : ℕ := if j < L then (L-1-j).choose k else 0

theorem hingeWeight_mono (k j : ℕ) : Monotone fun L => hingeWeight L k j := by
  intro L L' h
  change hingeWeight L k j ≤ hingeWeight L' k j
  unfold hingeWeight
  split_ifs with hj hj' hj'
  · exact Nat.choose_le_choose _ (by omega)
  · omega
  · exact Nat.zero_le _
  · rfl

/-- Write a degree-(k+2) binomial as a positive sum of puts (j-c)₊.
The common strike bound J may exceed the local upper occupancy L. -/
theorem choose_puts (J L c k : ℕ) (hL : L ≤ J) :
    (L-c).choose (k+2) = ∑ j ∈ range J, hingeWeight L k j * (j-c) := by
  have h := (choose_calls L (L-c) k (Nat.sub_le _ _)).symm
  rw [← sum_range_reflect (fun j => j.choose k * ((L-c)-(j+1))) L] at h
  calc
    _ = ∑ j ∈ range L, hingeWeight L k j * (j-c) := by
      rw [h]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      simp only [hingeWeight, if_pos hj']
      congr 1
      omega
    _ = _ := by
      apply sum_subset_zero_on_sdiff (range_mono hL)
      · intro j hj
        have hn : ¬ j < L := by simpa using (mem_sdiff.mp hj).2
        simp [hingeWeight, hn]
      · intro j hj
        rfl

section Linear

variable {K : Type*} [CommSemiring K]
variable {ι : Type*}

/-- Signed mass can be encoded in a ring; the identity itself only uses
the semiring operations. The atom labels need not be distinct. -/
def put (s : Finset ι) (w : ι → K) (atom : ι → ℕ) (j : ℕ) : K :=
  ∑ t ∈ s, w t * (↑(j-atom t) : K)

/-- The weighted binomial coefficient at a top-gap degree. -/
def gain (s : Finset ι) (w : ι → K) (atom : ι → ℕ) (L d : ℕ) : K :=
  ∑ t ∈ s, w t * ((L-atom t).choose d : K)

theorem gain_eq_puts (s : Finset ι) (w : ι → K) (atom : ι → ℕ) (J L k : ℕ)
    (hL : L ≤ J) :
    gain s w atom L (k+2) =
      ∑ j ∈ range J, (hingeWeight L k j : K) * put s w atom j := by
  classical
  unfold gain put
  simp_rw [choose_puts J L _ k hL, Nat.cast_sum, Nat.cast_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro t ht
  ring

end Linear

section Order

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {X I : Type*} [Preorder X]

/-- Nonnegative sums against the first two puts for every increasing test,
and pointwise nonnegativity at later strikes, imply all degree ≥ 2 gains. -/
theorem gain_nonneg_of_two_puts (grid : Finset X) (atoms : Finset I)
    (w f : X → K) (mass : X → I → K) (atom : X → I → ℕ)
    (L : X → ℕ) (J k : ℕ) (bound : ∀ x ∈ grid, L x ≤ J)
    (hL : Monotone L) (hw : ∀ x ∈ grid, 0 ≤ w x)
    (hf : ∀ x, 0 ≤ f x) (hfm : Monotone f)
    (h12 : ∀ j ∈ ({1,2} : Finset ℕ), ∀ H : X → K,
      (∀ x, 0 ≤ H x) → Monotone H →
      0 ≤ ∑ x ∈ grid, w x * H x * put atoms (mass x) (atom x) j)
    (hrest : ∀ x ∈ grid, ∀ j, 3 ≤ j → 0 ≤ put atoms (mass x) (atom x) j) :
    0 ≤ ∑ x ∈ grid, w x * f x * gain atoms (mass x) (atom x) (L x) (k+2) := by
  classical
  have expand : (∑ x ∈ grid, w x * f x * gain atoms (mass x) (atom x) (L x) (k+2)) =
      ∑ j ∈ range J, ∑ x ∈ grid,
        w x * (f x * (hingeWeight (L x) k j : K)) * put atoms (mass x) (atom x) j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [gain_eq_puts _ _ _ _ _ _ (bound x hx), mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [expand]
  apply sum_nonneg
  intro j hj
  by_cases hsmall : j = 1 ∨ j = 2
  · apply h12 j (by simpa using hsmall)
    · intro x
      exact mul_nonneg (hf x) (Nat.cast_nonneg _)
    · intro x y hxy
      exact mul_le_mul (hfm hxy) (by exact_mod_cast hingeWeight_mono k j (hL hxy))
        (Nat.cast_nonneg _) (hf _)
  · apply sum_nonneg
    intro x hx
    by_cases hz : j = 0
    · subst j
      simp [put]
    · exact mul_nonneg (mul_nonneg (hw x hx) (mul_nonneg (hf x) (Nat.cast_nonneg _)))
        (hrest x hx j (by omega))

end Order

end MO121687.TopHinge

end

section


namespace MO121687.TopHinge

open Finset

/-- Choose disjoint k- and d-element subsets in either order. -/
theorem disjoint_choose (L c d : ℕ) :
    L.choose c * (L-c).choose d = L.choose d * (L-d).choose c := by
  have h₁ := Nat.choose_mul (n := L) (k := c+d) (s := c) (by omega)
  have h₂ := Nat.choose_mul (n := L) (k := c+d) (s := d) (by omega)
  rw [show c+d-c=d by omega] at h₁
  rw [show c+d-d=c by omega, ← Nat.choose_symm_add (a:=c) (b:=d)] at h₂
  exact h₁.symm.trans h₂

section Binomial

variable {K : Type*} [CommSemiring K]

/-- Mass of c in L Bernoulli trials with hit and miss weights x and y. -/
def binMass (L : ℕ) (x y : K) (c : ℕ) : K :=
  x^c * y^(L-c) * (L.choose c : K)

theorem binMass_sum (L : ℕ) (x y : K) :
    ∑ c ∈ range (L+1), binMass L x y c = (x+y)^L := (add_pow _ _ _).symm

/-- Exact factorial moment of the number of misses. -/
theorem binMass_gain (L d : ℕ) (x y : K) :
    gain (range (L+1)) (binMass L x y) id L d =
      (L.choose d : K) * y^d * (x+y)^(L-d) := by
  classical
  unfold gain binMass
  by_cases hd : d ≤ L
  · have hi (c : ℕ) :
        x^c*y^(L-c)*(L.choose c : K)*((L-c).choose d : K) =
          (L.choose d:K)*y^d*(x^c*y^(L-d-c)*((L-d).choose c : K)) := by
      by_cases hc : c ≤ L-d
      · have hpow : L-c = d+(L-d-c) := by omega
        have hchoose : (L.choose c : K)*((L-c).choose d : K) =
            (L.choose d : K)*((L-d).choose c : K) := by
          simp only [← Nat.cast_mul]
          exact congrArg (Nat.cast : ℕ → K) (disjoint_choose L c d)
        rw [mul_assoc, hchoose, hpow, pow_add]
        ring
      · by_cases hcl : L < c
        · simp [Nat.choose_eq_zero_of_lt hcl, Nat.choose_eq_zero_of_lt (show L-d<c by omega)]
        · rw [Nat.choose_eq_zero_of_lt (show L-c<d by omega),
              Nat.choose_eq_zero_of_lt (show L-d<c by omega)]
          simp
    simp only [id_eq]
    simp_rw [hi]
    rw [←mul_sum]
    congr 1
    rw [add_pow]
    symm
    apply sum_subset (range_mono (by omega))
    intro c hc hnot
    have h : L-d < c := by simpa using hnot
    simp [Nat.choose_eq_zero_of_lt h]
  · have hd' : L < d := by omega
    simp only [id_eq, Nat.choose_eq_zero_of_lt hd', Nat.cast_zero, zero_mul]
    apply sum_eq_zero
    intro c hc
    simp [Nat.choose_eq_zero_of_lt (show L-c<d by omega)]

end Binomial

section Order

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I A : Type*}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem put_sub_call (S : Finset I) (w : I → K) (atom : I → ℕ) (j : ℕ) :
    put S w atom j - (∑ i ∈ S, w i * (↑(atom i-j):K)) =
      (↑j:K) * (∑ i ∈ S, w i) - ∑ i ∈ S, w i*(atom i:K) := by
  classical
  unfold put
  rw [←sum_sub_distrib, mul_sum, ←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases h : j ≤ atom i
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h]
    ring
  · have h' : atom i ≤ j := by omega
    rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero, Nat.cast_sub h']
    ring

/-- At strikes above the second law's support, equal mass and mean imply
nonnegativity of the put difference. -/
theorem put_ge_of_support (S : Finset I) (T : Finset A)
    (w : I → K) (v : A → K) (X : I → ℕ) (Y : A → ℕ) (j : ℕ)
    (hpos : ∀ i ∈ S, 0 ≤ w i)
    (hmass : ∑ i ∈ S, w i = ∑ i ∈ T, v i)
    (hmean : ∑ i ∈ S, w i*(X i:K) = ∑ i ∈ T, v i*(Y i:K))
    (hY : ∀ i ∈ T, Y i ≤ j ∨ v i=0) :
    0 ≤ put S w X j - put T v Y j := by
  have hzero : ∑ i ∈ T, v i * (↑(Y i-j):K) = 0 := by
    apply sum_eq_zero
    intro i hi
    rcases hY i hi with hy | hz
    · simp [Nat.sub_eq_zero_of_le hy]
    · simp [hz]
  have hx := put_sub_call S w X j
  have hy := put_sub_call T v Y j
  rw [hmass,hmean] at hx
  rw [hzero,sub_zero] at hy
  have hc : 0 ≤ ∑ i ∈ S, w i*(↑(X i-j):K) :=
    sum_nonneg fun i hi => mul_nonneg (hpos i hi) (Nat.cast_nonneg _)
  linarith

end Order

end MO121687.TopHinge

end

section


namespace MO121687.TopHinge

open Finset

/-- Rational mass of a selected/not-selected subset membership flag. -/
def bernMass (g k : ℕ) (i : Bool) : ℚ := if i then (k:ℚ)/g else 1-(k:ℚ)/g

def fourMass (g u v : ℕ) (i : Bool × Bool) : ℚ :=
  bernMass g u i.1 * bernMass g v i.2

def slots (q : ℕ) (i : Bool × Bool) : ℕ := q + 2*i.1.toNat + i.2.toNat

def hit (g : ℕ) : ℚ := 1/(g:ℚ)

def misses (g : ℕ) : ℚ := 1-hit g

def iid (g L : ℕ) : ℕ → ℚ := binMass L (hit g) (misses g)

def localGap (g L d q u v : ℕ) : ℚ :=
  (L.choose d : ℚ) * (misses g)^d - gain univ (fourMass g u v) (slots q) L d

def putGap (g L q u v j : ℕ) : ℚ :=
  put (range (L+1)) (iid g L) id j - put univ (fourMass g u v) (slots q) j

theorem iid_sum (g L : ℕ) : ∑ i ∈ range (L+1), iid g L i = 1 := by
  rw [iid, binMass_sum]
  simp [misses]

theorem iid_gain (g L d : ℕ) :
    gain (range (L+1)) (iid g L) id L d = (L.choose d : ℚ)*(misses g)^d := by
  rw [iid, binMass_gain]
  simp [misses]

theorem iid_mean (g L : ℕ) : ∑ i ∈ range (L+1), iid g L i*(i:ℚ) = (L:ℚ)*hit g := by
  have H := iid_gain g L 1
  simp only [gain,id_eq,Nat.choose_one_right,pow_one] at H
  have hsum : (∑ i ∈ range (L+1), iid g L i * ((L-i:ℕ):ℚ)) =
      (L:ℚ)*(∑ i ∈ range (L+1), iid g L i) - ∑ i ∈ range (L+1), iid g L i*(i:ℚ) := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [Nat.cast_sub (by simpa using hi : i ≤ L)]
    ring
  rw [hsum,iid_sum] at H
  unfold misses at H
  linarith

theorem four_sum (g u v : ℕ) : ∑ i, fourMass g u v i = 1 := by
  simp [Fintype.sum_prod_type, fourMass, bernMass]
  ring

theorem four_mean (g q u v : ℕ) (hg : g ≠ 0) :
    (∑ i, fourMass g u v i * (slots q i:ℚ)) = ((q*g+2*u+v:ℕ):ℚ)*hit g := by
  simp [Fintype.sum_prod_type, fourMass, bernMass, slots, hit,
    Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

theorem iid_nonneg (g L c : ℕ) (hg : 0 < g) : 0 ≤ iid g L c := by
  have h : (1:ℚ) ≤ g := by exact_mod_cast hg
  have hmiss : 0 ≤ misses g := by
    unfold misses hit
    exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < (g:ℚ))).mpr h)
  unfold iid binMass
  have : 0 ≤ hit g := by unfold hit; positivity
  positivity

/-- Every strike at or above three is automatically nonnegative for q=0. -/
theorem putGap_high (g u v j : ℕ) (hg : 0 < g) (hj : 3 ≤ j) :
    0 ≤ putGap g (2*u+v) 0 u v j := by
  unfold putGap
  apply put_ge_of_support
  · intro i hi
    exact iid_nonneg _ _ _ hg
  · rw [iid_sum, four_sum]
  · simp only [id_eq, iid_mean]
    simpa using (four_mean g 0 u v (Nat.ne_of_gt hg)).symm
  · intro i hi
    left
    obtain ⟨a,b⟩ := i
    cases a <;> cases b <;> simp [slots] <;> omega

/-- Exact gain-to-two-put interface; the weights vanish for all j≥L. -/
theorem localGap_expansion (g L q u v J k : ℕ) (hL : L ≤ J) :
    localGap g L (k+2) q u v =
      ∑ j ∈ range J, (hingeWeight L k j : ℚ) * putGap g L q u v j := by
  unfold localGap putGap
  rw [← iid_gain, gain_eq_puts _ _ _ J L k hL, gain_eq_puts _ _ _ J L k hL,
    ←sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- Explicit signed densities used in the finite-grid and analytic certificates. -/
theorem putGap_one (g L u v : ℕ) :
    putGap g L 0 u v 1 =
      misses g ^ L - (1-(u:ℚ)/g)*(1-(v:ℚ)/g) := by
  have hi : put (range (L+1)) (iid g L) id 1 = misses g ^ L := by
    unfold put
    rw [sum_eq_single 0]
    · simp [iid, binMass]
    · intro b hb hn
      have hz : 1-b=0 := by omega
      simp [hz]
    · simp
  unfold putGap
  rw [hi]
  simp [put, Fintype.sum_prod_type, slots, fourMass, bernMass]

theorem putGap_two (g L u v : ℕ) :
    putGap g L 0 u v 2 =
      2*(misses g)^L + (L:ℚ)*hit g*(misses g)^(L-1)
        - (1-(u:ℚ)/g)*(2-(v:ℚ)/g) := by
  have hi : put (range (L+1)) (iid g L) id 2 =
      2*(misses g)^L + (L:ℚ)*hit g*(misses g)^(L-1) := by
    cases L with
    | zero => simp [put, iid, binMass]
    | succ m =>
      unfold put
      rw [sum_range_succ', sum_range_succ']
      have hzero : ∀ k : ℕ, 2-(k+1+1)=0 := by intro k; omega
      simp [hzero, iid, binMass]
      ring
  unfold putGap
  rw [hi]
  simp [put,Fintype.sum_prod_type, slots, fourMass, bernMass]
  ring

theorem localGap_zero (g L q u v : ℕ) : localGap g L 0 q u v = 0 := by
  simp [localGap,gain,four_sum]

theorem slots_le_or_zero (g q u v : ℕ) (hg : 0<g) (i : Bool × Bool) :
    slots q i ≤ q*g+2*u+v ∨ fourMass g u v i = 0 := by
  have hq : q ≤ q*g := by simpa using (Nat.mul_le_mul_left q hg)
  obtain ⟨a,b⟩ := i
  cases a <;> cases b <;> by_cases hu : u=0 <;> by_cases hv : v=0 <;>
    simp [slots,fourMass,bernMass,hu,hv] <;> omega

theorem localGap_one (g q u v : ℕ) (hg : 0 < g) :
    localGap g (q*g+2*u+v) 1 q u v = 0 := by
  let L := q*g+2*u+v
  have H : gain univ (fourMass g u v) (slots q) L 1 =
      (L:ℚ)*(∑ i, fourMass g u v i) - ∑ i, fourMass g u v i*(slots q i:ℚ) := by
    simp only [gain, Nat.choose_one_right]
    rw [mul_sum, ←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rcases slots_le_or_zero g q u v hg i with h | h
    · rw [Nat.cast_sub h]; ring
    · simp [h]
  change (L.choose 1:ℚ)*(misses g)^1-gain _ _ _ _ _=0
  rw [H,four_sum,four_mean g q u v (by omega),Nat.choose_one_right,pow_one]
  change (L:ℚ)*misses g - ((L:ℚ)*1 - (L:ℚ)*hit g) = 0
  unfold misses
  ring

/-- Direct two-put reduction on the actual hypergeometric support. Only
monotonicity on the grid is needed, so zero extension beyond the support is
irrelevant. The increasing weight includes the coefficient of the exterior
polynomial at the prescribed lower monomial. -/
theorem localGap_nonneg_of_two_puts {X : Type*} [Preorder X]
    (grid : Finset X) (w f : X → ℚ) (g J : ℕ) (hg : 0<g)
    (u v : X → ℕ) (L : X → ℕ) (hdef : ∀ x ∈ grid, L x=2*u x+v x)
    (bound : ∀ x ∈ grid, L x ≤ J) (hL : MonotoneOn L (grid : Set X))
    (hw : ∀ x ∈ grid, 0≤w x) (hf : ∀ x ∈ grid, 0≤f x)
    (hfm : MonotoneOn f (grid : Set X))
    (h12 : ∀ j ∈ ({1,2}:Finset ℕ), ∀ H : X → ℚ,
      (∀ x ∈ grid, 0 ≤ H x) → MonotoneOn H (grid : Set X) →
      0 ≤ ∑ x ∈ grid, w x * H x * putGap g (L x) 0 (u x) (v x) j)
    (d : ℕ) :
    0 ≤ ∑ x ∈ grid, w x*f x*localGap g (L x) d 0 (u x) (v x) := by
  classical
  rcases d with _ | d
  · simp [localGap_zero]
  rcases d with _ | k
  · apply sum_nonneg
    intro x hx
    rw [hdef x hx,show 2*u x+v x=0*g+2*u x+v x by omega,
      localGap_one g 0 _ _ hg, mul_zero]
  have expand : (∑ x ∈ grid, w x*f x*localGap g (L x) (k+2) 0 (u x) (v x)) =
      ∑ j ∈ range J, ∑ x ∈ grid, w x*(f x*(hingeWeight (L x) k j:ℚ))*
        putGap g (L x) 0 (u x) (v x) j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [localGap_expansion _ _ _ _ _ _ _ (bound x hx), mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [expand]
  apply sum_nonneg
  intro j hj
  by_cases hsmall : j=1 ∨ j=2
  · apply h12 j (by simpa using hsmall)
    · intro x hx
      exact mul_nonneg (hf x hx) (Nat.cast_nonneg _)
    · intro x hx y hy hxy
      exact mul_le_mul (hfm hx hy hxy)
        (by exact_mod_cast hingeWeight_mono k j (hL hx hy hxy)) (Nat.cast_nonneg _) (hf y hy)
  · apply sum_nonneg
    intro x hx
    by_cases hj0 : j=0
    · subst j
      simp [putGap, put]
    · apply mul_nonneg (mul_nonneg (hw x hx) (mul_nonneg (hf x hx) (Nat.cast_nonneg _)))
      rw [hdef x hx]
      exact putGap_high _ _ _ _ hg (by omega)

end MO121687.TopHinge

end

section


namespace MO121687.Full
open Finset MvPolynomial
open MO121687.TopHinge (bernMass fourMass slots misses localGap)

def totalSlots (q g u v : ℕ) : ℕ := q*g+2*u+v

noncomputable def topElem {σ : Type*} (a t : Poly σ) (h e k : ℕ) : Poly σ :=
  elem ((a::List.replicate h t).map (·^e)) k

theorem miss_ratio (h : ℕ) : misses (h+1) = (h:ℚ)/(h+1) := by
  simp only [TopHinge.misses,TopHinge.hit,Nat.cast_add_one]
  field_simp
  ring

private theorem count_true (h k : ℕ) :
    (((h+1).choose (k+1):ℚ))*bernMass (h+1) (k+1) true = h.choose k := by
  have hc := Nat.add_one_mul_choose_eq h k
  have hc' : ((h:ℚ)+1)*(h.choose k:ℚ) = ((h+1).choose (k+1):ℚ)*((k:ℚ)+1) := by
    exact_mod_cast hc
  simp only [bernMass,if_true,Nat.cast_add_one]
  field_simp
  nlinarith

private theorem count_false (h k : ℕ) :
    (((h+1).choose k:ℚ))*bernMass (h+1) k false = h.choose k := by
  cases k with
  | zero => simp [bernMass]
  | succ k =>
    have ht := count_true h k
    rw [show bernMass (h+1) (k+1) false = 1-bernMass (h+1) (k+1) true by rfl,
      mul_sub,mul_one]
    rw [ht,Nat.choose_succ_succ,Nat.cast_add]
    ring

/-- Closed elementary sum for one lower predecessor and h equal top entries. -/
theorem topElem_flags {σ : Type*} (a t : Poly σ) (h e k : ℕ) :
    topElem a t h e k =
    (↑((h+1).choose k) : Poly σ) * ∑ i : Bool,
      C (bernMass (h+1) k i) * a^(e*i.toNat) * t^(e*(k-i.toNat)) := by
  cases k with
  | zero => simp [topElem,bernMass]
  | succ k =>
    simp only [topElem,List.map_cons,List.map_replicate,elem,elem_replicate]
    have hf := congrArg (C (σ:=σ) (R:=ℚ)) (count_false h (k+1))
    have ht := congrArg (C (σ:=σ) (R:=ℚ)) (count_true h k)
    simp only [map_mul,map_natCast] at hf ht
    rw [Fintype.sum_bool,mul_add]
    simp only [Bool.toNat_true,Bool.toNat_false,mul_one,mul_zero,pow_zero,mul_one,Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub,←pow_mul]
    rw [← hf,← ht]
    ring

/-- Contribution of the top group after fixing both internal subset sizes. -/
noncomputable def selectedTop {σ : Type*} (a t : Poly σ) (h q u v : ℕ) : Poly σ :=
  (a*t^h)^q * topElem a t h 2 u * topElem a t h 1 v

theorem selectedTop_diag {σ : Type*} (a : Poly σ) (h q u v : ℕ) :
    selectedTop a a h q u v =
      ((h+1).choose u : Poly σ) * ((h+1).choose v : Poly σ)*a^(totalSlots q (h+1) u v) := by
  have H (e k : ℕ) : topElem a a h e k = ((h+1).choose k:Poly σ)*a^(e*k) := by
    rw [topElem,←List.replicate_succ,List.map_replicate,elem_replicate,←pow_mul]
  rw [selectedTop,H,H,totalSlots,one_mul,←pow_succ',←pow_mul]
  rw [Nat.mul_comm q (h+1),pow_add,pow_add]
  ring

private theorem slots_factor {σ : Type*} (a t : Poly σ) (h q u v : ℕ) (i j : Bool) :
    (a*t^h)^q*(C (bernMass (h+1) u i)*a^(2*i.toNat)*t^(2*(u-i.toNat)))*
      (C (bernMass (h+1) v j)*a^(1*j.toNat)*t^(1*(v-j.toNat))) =
    C (fourMass (h+1) u v (i,j))*a^(slots q (i,j))*t^(totalSlots q (h+1) u v-slots q (i,j)) := by
  by_cases hi : i.toNat ≤ u
  · by_cases hj : j.toNat ≤ v
    · have he : totalSlots q (h+1) u v - slots q (i,j) =
          h*q + 2*(u-i.toNat)+(v-j.toNat) := by
        unfold totalSlots slots
        simp only [Nat.mul_add,Nat.mul_one]
        rw [Nat.mul_comm q h]
        omega
      rw [he]
      simp only [fourMass,slots,map_mul,mul_pow,←pow_mul,pow_add,one_mul]
      ring
    · cases j <;> simp_all [fourMass,bernMass,Bool.toNat]
  · cases i <;> simp_all [fourMass,bernMass,Bool.toNat]

private theorem double_sum {A : Type*} [CommSemiring A] (B c e : A) (f g : Bool → A) :
    B*(c*∑ i,f i)*(e*∑ j,g j)=c*e*∑ i,∑ j,B*f i*g j := by
  simp only [Fintype.sum_bool]
  ring

theorem selectedTop_old {σ : Type*} (a t : Poly σ) (h q u v : ℕ) :
    selectedTop a t h q u v =
      ((h+1).choose u:Poly σ)*((h+1).choose v:Poly σ)*
      ∑ j : Bool×Bool, C (fourMass (h+1) u v j)*a^(slots q j)*t^(totalSlots q (h+1) u v-slots q j) := by
  rw [selectedTop,topElem_flags,topElem_flags,Fintype.sum_prod_type]
  let f (i : Bool) := C (bernMass (h+1) u i)*a^(2*i.toNat)*t^(2*(u-i.toNat))
  let e (j : Bool) := C (bernMass (h+1) v j)*a^(1*j.toNat)*t^(1*(v-j.toNat))
  refine (double_sum ((a*t^h)^q) ((h+1).choose u : Poly σ) ((h+1).choose v : Poly σ) f e).trans ?_
  apply congrArg (((h+1).choose u : Poly σ)*((h+1).choose v:Poly σ) * ·)
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => slots_factor a t h q u v i j

/-- After top averaging the scalar gain is exactly the four-atom local gap,
including both independent subset layers and q baseline copies per label. -/
theorem selectedTop_gain {σ : Type*} (a z : Poly σ) (h q u v : ℕ) :
    let g := h+1
    let L := totalSlots q g u v
    let t := a+C (misses g)*z
    selectedTop t t h q u v - selectedTop a (a+z) h q u v =
      (g.choose u:Poly σ)*(g.choose v:Poly σ)*
      ∑ d ∈ range (L+1), C (localGap g L d q u v)*a^(L-d)*z^d := by
  dsimp only
  rw [selectedTop_diag,selectedTop_old,←mul_sub]
  congr 1
  apply local_gain_identity
  · rfl
  · intro j _
    exact TopHinge.slots_le_or_zero _ _ _ _ (by omega) _

end MO121687.Full

end

section


namespace MO121687.Full
open MvPolynomial

theorem elem_over {A : Type*} [CommSemiring A] (xs : List A) (k : ℕ) (h : xs.length < k) :
    elem xs k = 0 := by
  induction xs generalizing k with
  | nil => cases k with | zero => simp at h | succ _ => rfl
  | cons x xs ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      simp only [List.length_cons] at h
      rw [elem,ih _ (by omega),ih _ (by omega),mul_zero,add_zero]

theorem recover_elem {σ : Type*} (xs : List (Poly σ)) (k : ℕ) :
    (xs.length.choose k : Poly σ)*elemMean xs k = elem xs k := by
  by_cases hk : k ≤ xs.length
  · have hn : (xs.length.choose k:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    rw [elemMean,←mul_assoc,←MvPolynomial.C_eq_coe_nat,←map_mul]
    simp [hn]
  · simp [elemMean,elem_over xs k (by omega)]

/-- Removing any number of exterior selections replaces them by powers of
the predecessor. The proof uses the one-deletion bound successively. -/
theorem elemMean_deletions {σ : Type*} (a : Poly σ) (xs : List (Poly σ))
    (ha : Positive a) (hp : ∀ x ∈ xs, Positive x) (hb : ∀ x ∈ xs, Below x a)
    {l k : ℕ} (hlk : l ≤ k) (hk : k ≤ xs.length) :
    Below (elemMean xs k) (a^(k-l)*elemMean xs l) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hlk
  induction j with
  | zero => simp [Below]
  | succ j ih =>
    have hs := elemMean_delete a xs hp hb (k:=l+j) (by omega)
    have hi := (ih (by omega) (by omega)).mul_right ha
    intro m
    apply (hs m).trans
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,pow_succ,mul_comm,mul_assoc,mul_left_comm] using hi m

theorem below_product {σ : Type*} {x y u v : Poly σ} (h : Below x y) (g : Below u v)
    (hu : Positive u) (hy : Positive y) : Below (x*u) (y*v) := by
  intro m
  apply (h.mul_right hu m).trans
  simpa [mul_comm] using g.mul_right hy m

noncomputable def exterior {σ : Type*} (pre : List (Poly σ)) (q s b : ℕ) (i : ℕ×ℕ) : Poly σ :=
  pre.prod^q * elemMean (pre.map (·^2)) (s-i.1) * elemMean pre (b-i.2)

def layerSupport (k g s : ℕ) : Finset ℕ :=
  (Finset.range (s+1)).filter (fun u => u ≤ g ∧ s-u ≤ k)

def grid (k g s b : ℕ) : Finset (ℕ×ℕ) := layerSupport k g s ×ˢ layerSupport k g b

theorem mem_grid {k g s b : ℕ} {i : ℕ×ℕ} :
    i ∈ grid k g s b ↔
      ((i.1 ≤ s ∧ i.1 ≤ g ∧ s-i.1 ≤ k) ∧ (i.2 ≤ b ∧ i.2 ≤ g ∧ b-i.2 ≤ k)) := by
  simp only [grid,layerSupport,Finset.mem_product,Finset.mem_filter,Finset.mem_range_succ_iff]

theorem list_prod_positive {σ : Type*} (xs : List (Poly σ)) (hp : ∀ x∈xs, Positive x) :
    Positive xs.prod := by
  induction xs with
  | nil => exact Positive.one
  | cons x xs ih =>
    rw [List.prod_cons]
    exact (hp x (by simp)).mul (ih (fun y hy => hp y (by simp [hy])))

theorem exterior_positive {σ : Type*} (pre : List (Poly σ)) (q s b : ℕ) (i : ℕ×ℕ)
    (hp : ∀ x∈pre, Positive x) : Positive (exterior pre q s b i) := by
  have hs : ∀ y∈pre.map (·^2), Positive y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (hp _ hx).pow 2
  exact (((list_prod_positive pre hp).pow q).mul (elemMean_positive _ hs _)).mul
    (elemMean_positive _ hp _)

noncomputable def exteriorTest {σ : Type*} (pre : List (Poly σ)) (a : Poly σ)
    (q g s b d : ℕ) (i : ℕ×ℕ) : Poly σ :=
  if d ≤ q*g+2*i.1+i.2 then exterior pre q s b i*a^(q*g+2*i.1+i.2-d) else 0

theorem exteriorTest_positive {σ : Type*} (pre : List (Poly σ)) (a : Poly σ)
    (q g s b d : ℕ) (i : ℕ×ℕ) (hp : ∀ x∈pre, Positive x) (ha : Positive a) :
    Positive (exteriorTest pre a q g s b d i) := by
  unfold exteriorTest
  split
  · exact (exterior_positive _ _ _ _ _ hp).mul (ha.pow _)
  · exact Positive.zero

theorem exteriorTest_mono {σ : Type*} (pre : List (Poly σ)) (a : Poly σ)
    (q g s b d : ℕ) (hp : ∀ x∈pre, Positive x) (ha : Positive a)
    (hb : ∀ x∈pre, Below x a) (m : σ →₀ ℕ) :
    MonotoneOn (fun i => (exteriorTest pre a q g s b d i).coeff m)
      (grid pre.length g s b : Set (ℕ×ℕ)) := by
  intro i hi j hj hij
  obtain ⟨⟨hi₁,_,hi₃⟩,⟨hi₄,_,hi₆⟩⟩ := mem_grid.mp hi
  obtain ⟨⟨hj₁,_,_⟩,⟨hj₄,_,_⟩⟩ := mem_grid.mp hj
  have hu := hij.1
  have hv := hij.2
  by_cases hd : d ≤ q*g+2*i.1+i.2
  · have hdj : d ≤ q*g+2*j.1+j.2 := by omega
    simp only [exteriorTest,if_pos hd,if_pos hdj]
    have hp₂ : ∀ y∈pre.map (·^2), Positive y := by
      intro y hy; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy; exact (hp _ hx).pow 2
    have hb₂ : ∀ y∈pre.map (·^2), Below y (a^2) := by
      intro y hy; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      simpa only [pow_two] using below_product (hb _ hx) (hb _ hx) (hp _ hx) ha
    have h₁ := elemMean_deletions (a^2) (pre.map (·^2)) (ha.pow 2) hp₂ hb₂
      (l:=s-j.1) (k:=s-i.1) (by omega) (by simpa only [List.length_map] using hi₃)
    have h₂ := elemMean_deletions a pre ha hp hb (l:=b-j.2) (k:=b-i.2) (by omega) hi₆
    have hh := below_product h₁ h₂ (elemMean_positive _ hp _)
      (((ha.pow 2).pow _).mul (elemMean_positive _ hp₂ _))
    have H := (hh.mul_right ((list_prod_positive pre hp).pow q)).mul_right (ha.pow (q*g+2*i.1+i.2-d))
    have he : q*g+2*j.1+j.2-d = 2*((s-i.1)-(s-j.1))+((b-i.2)-(b-j.2))+(q*g+2*i.1+i.2-d) := by omega
    rw [he,pow_add,pow_add,pow_mul]
    simpa only [exterior,mul_comm,mul_assoc,mul_left_comm] using H m
  · simpa [exteriorTest,hd] using exteriorTest_positive pre a q g s b d j hp ha m

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MvPolynomial

theorem Below.refl {σ : Type*} (p : Poly σ) : Below p p := fun _ => le_rfl
theorem Below.trans {σ : Type*} {p q r : Poly σ} (h : Below p q) (g : Below q r) : Below p r :=
  fun m => (h m).trans (g m)

/-- Raising g-1 identical highest coordinates and their predecessor to their mean
preserves the sum of all inputs. -/
theorem merge_sum {σ : Type*} (a z : Poly σ) (h : ℕ) :
    a + h • (a+z) = (h+1) • (a+C ((h:ℚ)/(h+1))*z) := by
  have hc : C ((h:ℚ)+1)*C ((h:ℚ)/(h+1)) = (h:Poly σ) := by
    rw [← map_mul, show ((h:ℚ)+1)*((h:ℚ)/(h+1)) = h by field_simp, map_natCast]
  simp only [nsmul_eq_mul,Nat.cast_add_one,map_add,map_one,map_natCast] at hc ⊢
  calc
    _ = (↑h+1)*a+↑h*z := by ring
    _ = (↑h+1)*a+((↑h+1)*C ((h:ℚ)/(h+1)))*z := by rw [hc]
    _ = _ := by ring

/-- Strictly lower inputs are the prefix; the former top level is a+z.
The local inequality can be checked once with arbitrary positive
polynomials, then iterated without rebuilding a cumulative substitution. -/
def MergeCondition {σ : Type*} (n : ℕ) (F : List (Poly σ) → Poly σ) : Prop :=
  ∀ (pre : List (Poly σ)) (a z : Poly σ) (h : ℕ),
    pre.length+(h+1)=n → 0<h →
    (∀ x ∈ pre, Positive x) → (∀ x ∈ pre, Below x a) → Positive a → Positive z →
    Below (F (pre++a::List.replicate h (a+z)))
      (F (pre++List.replicate (h+1) (a+C ((h:ℚ)/(h+1))*z)))

private theorem collapse {σ : Type*} {n : ℕ} {F : List (Poly σ) → Poly σ}
    (step : MergeCondition n F) (pre : List (Poly σ)) (top : Poly σ) (h : ℕ)
    (hn : pre.length+h=n) (hh : 0<h) (ht : Positive top)
    (hp : ∀ x ∈ pre, Positive x) (hs : pre.Pairwise Below) (hb : ∀ x ∈ pre, Below x top) :
    ∃ u, (pre++List.replicate h top).sum = (List.replicate n u).sum ∧
      Below (F (pre++List.replicate h top)) (F (List.replicate n u)) := by
  induction pre using List.reverseRecOn generalizing top h with
  | nil =>
    have e : h = n := by simpa using hn
    subst h
    exact ⟨top,by simp,by simpa using (Below.refl (F (List.replicate n top)))⟩
  | append_singleton pre a ih =>
    have pn : pre.length+(h+1) = n := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hn
    have ha := hp a (by simp)
    have hba := hb a (by simp)
    have ppos : ∀ x∈pre, Positive x := fun x hx => hp x (by simp [hx])
    have hpa : ∀ x∈pre, Below x a :=
      fun x hx => (List.pairwise_append.mp hs).2.2 x hx a (by simp)
    let z := top-a
    let p : ℚ := (h:ℚ)/(h+1)
    let u := a+C p*z
    have hz : Positive z := (below_iff _ _).mp hba
    have hz' : Positive (C p*z) := (Positive.const (by dsimp [p]; positivity)).mul hz
    have hu : Positive u := ha.add hz'
    have hau : Below a u := by
      rw [below_iff]
      simpa [u] using hz'
    have hstep := step pre a z h pn hh ppos hpa ha hz
    have hadd : a+z=top := by dsimp [z]; ring
    rw [hadd] at hstep
    obtain ⟨v,hv,hvle⟩ := ih u (h+1) pn (by omega) hu ppos
      (List.pairwise_append.mp hs).1 (fun x hx => (hpa x hx).trans hau)
    refine ⟨v,?_,?_⟩
    · have hsum := merge_sum a z h
      rw [hadd] at hsum
      change a+h • top=(h+1) • u at hsum
      simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero,List.sum_replicate] at hv ⊢
      rw [add_assoc,hsum]
      exact hv
    · simpa [List.append_assoc] using hstep.trans hvle

/-- Global averaging on any nonempty sorted positive list. -/
theorem global_average {σ : Type*} {n r : ℕ} {F : List (Poly σ) → Poly σ}
    (step : MergeCondition n F) (diag : ∀ u, F (List.replicate n u) = u^r)
    (xs : List (Poly σ)) (hlen : xs.length=n) (hn : 0<n)
    (hp : ∀ x∈xs, Positive x) (hs : xs.Pairwise Below) :
    Below (F xs) ((C (1/(n:ℚ))*xs.sum)^r) := by
  induction xs using List.reverseRecOn with
  | nil => simp at hlen; omega
  | append_singleton pre a _ =>
    have hlen' : pre.length+1 = n := by simpa using hlen
    have hc := collapse step pre a 1 hlen' (by decide) (hp a (by simp))
      (fun x hx => hp x (by simp [hx])) (List.pairwise_append.mp hs).1
      (fun x hx => (List.pairwise_append.mp hs).2.2 x hx a (by simp))
    obtain ⟨v,hv,hvle⟩ := hc
    simp only [List.replicate_one] at hv hvle
    rw [diag] at hvle
    have he : C (1/(n:ℚ))*(pre++[a]).sum = v := by
      have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      rw [hv,List.sum_replicate,nsmul_eq_mul,←mul_assoc,←MvPolynomial.C_eq_coe_nat,←map_mul]
      simp [hnq]
    rwa [he]

end MO121687.Full

end

section


/-! Finite upper-set comparisons for signed weight grids in MO 121687. -/

namespace MO121687.TopOrder

open scoped BigOperators

variable {α β 𝕜 : Type*} [Preorder α] [Preorder β]
variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Being an upper set is understood relative to a finite support. -/
def UpperIn (s t : Finset α) : Prop :=
  ∀ ⦃i j⦄, i ∈ t → j ∈ s → i ≤ j → j ∈ t

/-- Every relative upper set has nonnegative signed mass. -/
def UpperMass {R : Type*} [AddCommMonoid R] [Preorder R] (s : Finset α) (w : α → R) : Prop :=
  ∀ t ⊆ s, UpperIn s t → 0 ≤ ∑ i ∈ t, w i

/-- Remove the lowest level of a nonnegative increasing test to pass from upper
set indicators to every nonnegative increasing test. -/
theorem weighted_sum_nonneg {s : Finset α} {w f : α → 𝕜}
    (hw : UpperMass s w) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hmono : MonotoneOn f (s : Set α)) : 0 ≤ ∑ i ∈ s, f i * w i := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hmin⟩ := s.exists_min_image f hs
      let t := s.filter (fun i => f a < f i)
      have hts : t ⊆ s := Finset.filter_subset _ _
      have hlt : t ⊂ s := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨hts, ?_⟩
        intro heq
        have hat : a ∈ t := heq.symm ▸ ha
        simp [t] at hat
      have hut : UpperIn s t := by
        intro i j hi hj hij
        obtain ⟨his, hfi⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hj, hfi.trans_le (hmono his hj hij)⟩
      have hwt : UpperMass t w := by
        intro u hu huu
        apply hw u (hu.trans hts)
        intro i j hi hj hij
        exact huu hi (hut (hu hi) hj hij) hij
      have hsmall := ih t hlt hwt
        (f := fun i => f i - f a)
        (fun i hit => sub_nonneg.mpr (hmin i (hts hit)))
        (fun i hi j hj hij => sub_le_sub_right (hmono (hts hi) (hts hj) hij) _)
      have htotal : 0 ≤ ∑ i ∈ s, w i := hw s (by rfl) (by intro i j hi hj hij; exact hj)
      have hsame : (∑ i ∈ t, (f i - f a) * w i) =
          ∑ i ∈ s, (f i - f a) * w i := by
        apply Finset.sum_subset hts
        intro i his hit
        have heq : f i = f a := by
          apply le_antisymm _ (hmin i his)
          exact le_of_not_gt (fun h => hit (Finset.mem_filter.mpr ⟨his, h⟩))
        rw [heq, sub_self, zero_mul]
      rw [hsame] at hsmall
      calc
        0 ≤ (∑ i ∈ s, (f i - f a) * w i) + f a * ∑ i ∈ s, w i :=
          add_nonneg hsmall (mul_nonneg (hf a ha) htotal)
        _ = ∑ i ∈ s, f i * w i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

omit [IsStrictOrderedRing 𝕜] in
/-- Restriction to an upper subset preserves the comparison. -/
theorem upperMass_restrict {s u : Finset α} {w : α → 𝕜}
    (hw : UpperMass s w) (hus : u ⊆ s) (hu : UpperIn s u) : UpperMass u w := by
  intro t htu ht
  apply hw t (htu.trans hus)
  intro i j hi hj hij
  exact ht hi (hu (htu hi) hj hij) hij

/-- An increasing likelihood multiplier transfers all upper-set inequalities. -/
theorem upperMass_mul {s : Finset α} {w r : α → 𝕜}
    (hw : UpperMass s w) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hm : MonotoneOn r (s : Set α)) : UpperMass s (fun i => r i * w i) := by
  intro t hts ht
  exact weighted_sum_nonneg (upperMass_restrict hw hts ht)
    (fun i hi => hr i (hts hi)) (fun i hi j hj hij => hm (hts hi) (hts hj) hij)

/-- Signed-mass comparison in the usual two-measure form. -/
theorem test_sum_le {s : Finset α} {a b f : α → 𝕜}
    (hw : UpperMass s (fun i => b i - a i)) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hm : MonotoneOn f (s : Set α)) :
    ∑ i ∈ s, f i * a i ≤ ∑ i ∈ s, f i * b i := by
  have h := weighted_sum_nonneg hw hf hm
  simpa only [mul_sub, Finset.sum_sub_distrib, sub_nonneg] using h

/-- Lift independent one-dimensional upper-set comparisons to any increasing
nonnegative test on their product. The total masses need not be normalized. -/
theorem product_test_sum_le {s : Finset α} {t : Finset β}
    {a b : α → 𝕜} {c d : β → 𝕜} {f : α → β → 𝕜}
    (hab : UpperMass s (fun i => b i - a i))
    (hcd : UpperMass t (fun j => d j - c j))
    (ha : ∀ i ∈ s, 0 ≤ a i) (hd : ∀ j ∈ t, 0 ≤ d j)
    (hf : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ f i j)
    (hmx : ∀ j ∈ t, MonotoneOn (fun i => f i j) (s : Set α))
    (hmy : ∀ i ∈ s, MonotoneOn (f i) (t : Set β)) :
    ∑ i ∈ s, (∑ j ∈ t, f i j * c j) * a i ≤
      ∑ i ∈ s, (∑ j ∈ t, f i j * d j) * b i := by
  calc
    _ ≤ ∑ i ∈ s, (∑ j ∈ t, f i j * d j) * a i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (test_sum_le hcd (hf i hi) (hmy i hi)) (ha i hi)
    _ ≤ _ := by
      apply test_sum_le hab
      · intro i hi
        exact Finset.sum_nonneg (fun j hj => mul_nonneg (hf i hi j hj) (hd j hj))
      · intro i hi k hk hik
        exact Finset.sum_le_sum (fun j hj =>
          mul_le_mul_of_nonneg_right (hmx j hj hi hk hik) (hd j hj))

omit [IsStrictOrderedRing 𝕜] in
/-- On a finite chain, testing each tail suffices for every upper set. -/
theorem upperMass_of_tail_sums {ι : Type*} [LinearOrder ι] {s : Finset ι} {w : ι → 𝕜}
    (h : ∀ i ∈ s, 0 ≤ ∑ j ∈ s.filter (fun j => i ≤ j), w j) : UpperMass s w := by
  classical
  intro t hts ht
  by_cases hne : t.Nonempty
  · let i := t.min' hne
    have hi : i ∈ t := Finset.min'_mem _ _
    have heq : t = s.filter (fun j => i ≤ j) := by
      ext j
      constructor
      · intro hj
        exact Finset.mem_filter.mpr ⟨hts hj, t.min'_le j hj⟩
      · intro hj
        obtain ⟨hjs, hij⟩ := Finset.mem_filter.mp hj
        exact ht hi hjs hij
    rw [heq]
    exact h i (hts hi)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- A relative upper-set indicator is a nonnegative increasing test. -/
theorem upperMass_iff_tests {s : Finset α} {w : α → 𝕜} :
    UpperMass s w ↔ ∀ f : α → 𝕜, (∀ i ∈ s, 0 ≤ f i) → MonotoneOn f (s : Set α) →
      0 ≤ ∑ i ∈ s, f i * w i := by
  classical
  refine ⟨fun hw f hf hm => weighted_sum_nonneg hw hf hm, ?_⟩
  intro h t hts ht
  let f : α → 𝕜 := fun i => if i ∈ t then 1 else 0
  have hmono : MonotoneOn f (s : Set α) := by
    intro i hi j hj hij
    by_cases hit : i ∈ t
    · simp [f, hit, ht hit hj hij]
    · by_cases hjt : j ∈ t <;> simp [f, hit, hjt]
  have hsum := h f (by intro i hi; by_cases ht' : i ∈ t <;> simp [f, ht']) hmono
  have heq : s.filter (· ∈ t) = t := by ext i; simp [and_iff_right_of_imp (@hts i)]
  rw [← heq, Finset.sum_filter]
  simpa [f, ite_mul] using hsum

/-- Product upper set comparison for independent positive marginals. -/
theorem upperMass_product {s : Finset α} {t : Finset β}
    {a b : α → 𝕜} {c d : β → 𝕜}
    (hab : UpperMass s (fun i => b i - a i))
    (hcd : UpperMass t (fun j => d j - c j))
    (ha : ∀ i ∈ s, 0 ≤ a i) (hd : ∀ j ∈ t, 0 ≤ d j) :
    UpperMass (s ×ˢ t) (fun z => b z.1 * d z.2 - a z.1 * c z.2) := by
  rw [upperMass_iff_tests]
  intro f hf hm
  have hp := product_test_sum_le (f := fun i j => f (i,j)) hab hcd ha hd
    (by intro i hi j hj; exact hf _ (Finset.mem_product.mpr ⟨hi, hj⟩))
    (by
      intro j hj i hi k hk hik
      exact hm (Finset.mem_product.mpr ⟨hi,hj⟩) (Finset.mem_product.mpr ⟨hk,hj⟩) ⟨hik,le_rfl⟩)
    (by
      intro i hi j hj k hk hjk
      exact hm (Finset.mem_product.mpr ⟨hi,hj⟩) (Finset.mem_product.mpr ⟨hi,hk⟩) ⟨le_rfl,hjk⟩)
  simp_rw [Finset.sum_mul] at hp
  rw [Finset.sum_product]
  simp_rw [mul_sub, Finset.sum_sub_distrib, sub_nonneg]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hp

/-- A product reference can be reweighted separately in each axis. The target
marginals may vanish on lower tails, while reference marginals must be positive
on the listed finite supports. -/
theorem upperMass_product_reweight {s : Finset α} {t : Finset β}
    {u U : α → 𝕜} {v V : β → 𝕜} {w : α × β → 𝕜}
    (hu : ∀ i ∈ s, 0 < u i) (hv : ∀ j ∈ t, 0 < v j)
    (hU : ∀ i ∈ s, 0 ≤ U i) (hV : ∀ j ∈ t, 0 ≤ V j)
    (hxu : MonotoneOn (fun i => U i / u i) (s : Set α))
    (hxv : MonotoneOn (fun j => V j / v j) (t : Set β))
    (hw : UpperMass (s ×ˢ t) (fun z => u z.1 * v z.2 * w z)) :
    UpperMass (s ×ˢ t) (fun z => U z.1 * V z.2 * w z) := by
  let r : α × β → 𝕜 := fun z => (U z.1 / u z.1) * (V z.2 / v z.2)
  have hr {z} (hz : z ∈ s ×ˢ t) : 0 ≤ r z :=
    mul_nonneg (div_nonneg (hU _ (Finset.mem_product.mp hz).1) (hu _ (Finset.mem_product.mp hz).1).le)
      (div_nonneg (hV _ (Finset.mem_product.mp hz).2) (hv _ (Finset.mem_product.mp hz).2).le)
  have hm : MonotoneOn r (↑(s ×ˢ t) : Set (α × β)) := by
    intro z hz zz hzz hle
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hz
    obtain ⟨hi',hj'⟩ := Finset.mem_product.mp hzz
    exact mul_le_mul (hxu hi hi' hle.1) (hxv hj hj' hle.2)
      (div_nonneg (hV _ hj) (hv _ hj).le) (div_nonneg (hU _ hi') (hu _ hi').le)
  have h := upperMass_mul hw (fun z hz => hr hz) hm
  intro q hq hh
  refine (h q hq hh).trans_eq (Finset.sum_congr rfl ?_)
  intro z hz
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp (hq hz)
  dsimp [r]
  field_simp [(hu _ hi).ne', (hv _ hj).ne']

/-- Adjacent cross products suffice for monotone likelihood ratios even when
the target weights have initial zeros. -/
theorem monotoneOn_ratio_Icc {lo hi : ℕ} {u U : ℕ → 𝕜}
    (hu : ∀ i ∈ Set.Icc lo hi, 0 < u i)
    (h : ∀ i, lo ≤ i → i < hi → U i * u (i+1) ≤ U (i+1) * u i) :
    MonotoneOn (fun i => U i / u i) (Set.Icc lo hi) := by
  intro i hi' j hj hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have hj' : j ∈ Set.Icc lo hi := ⟨hi'.1.trans hij,Nat.le_of_succ_le hj.2⟩
    exact (ih hj').trans ((div_le_div_iff₀ (hu j hj') (hu _ hj)).mpr (h j hj'.1 hj.2))

/-- Deleting zero-mass points preserves an upper-set comparison, even if the
remaining support is not itself an upper set. -/
theorem upperMass_support {R : Type*} [AddCommMonoid R] [Preorder R] {s t : Finset α}
    {w : α → R} (h : UpperMass s w) (ht : t ⊆ s)
    (hz : ∀ i ∈ s, i ∉ t → w i = 0) : UpperMass t w := by
  classical
  intro q hq hh
  let v := s.filter fun j => ∃ i ∈ q, i ≤ j
  have hvs : v ⊆ s := Finset.filter_subset _ _
  have hqv : q ⊆ v := fun i hi => Finset.mem_filter.mpr ⟨ht (hq hi),i,hi,le_rfl⟩
  have hv : UpperIn s v := by
    intro i j hi hj hij
    obtain ⟨k,hk,hki⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨hj,k,hk,hki.trans hij⟩
  have heq : ∑ i ∈ q, w i = ∑ i ∈ v, w i := by
    apply Finset.sum_subset hqv
    intro i hi hni
    apply hz i (hvs hi)
    intro hit
    obtain ⟨k,hk,hki⟩ := (Finset.mem_filter.mp hi).2
    exact hni (hh hk hit hki)
  rw [heq]
  exact h v hvs hv

/-- Extending a verified core grid by nonnegative masses is valid even when
the new points have no likelihood ratio against the reference core. -/
theorem upperMass_nonneg_extension {s t : Finset α} {w : α → 𝕜}
    (h : UpperMass t w) (ht : t ⊆ s) (hz : ∀ i ∈ s, i ∉ t → 0 ≤ w i) :
    UpperMass s w := by
  classical
  intro q hq hh
  have hqt : UpperIn t (q ∩ t) := by
    intro i j hi hj hij
    exact Finset.mem_inter.mpr ⟨hh (Finset.mem_inter.mp hi).1 (ht hj) hij,hj⟩
  refine (h (q ∩ t) Finset.inter_subset_right hqt).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
  intro i hi hin
  apply hz i (hq hi)
  exact fun hit => hin (Finset.mem_inter.mpr ⟨hi,hit⟩)

end MO121687.TopOrder

end

section


namespace MO121687.Full
open Finset MvPolynomial
open MO121687.TopHinge (fourMass slots misses localGap)
open MO121687.TopOrder (UpperMass weighted_sum_nonneg)

noncomputable def component {σ : Type*} (q s b : ℕ) (xs : List (Poly σ)) : Poly σ :=
  xs.prod^q*elem (xs.map (·^2)) s*elem xs b

def region (s b : ℕ) := range (s+1) ×ˢ range (b+1)

noncomputable def rawExt {σ : Type*} (pre : List (Poly σ)) (q s b : ℕ) (i : ℕ×ℕ) :=
  pre.prod^q*elem (pre.map (·^2)) (s-i.1)*elem pre (b-i.2)

/-- Partition the two global elementary sums by their numbers of selected
top labels. This is the exact fixed-size conditioning step. -/
theorem component_split {σ : Type*} (pre : List (Poly σ)) (a t : Poly σ)
    (h q s b : ℕ) :
    component q s b (pre++a::List.replicate h t) =
      ∑ i ∈ region s b, rawExt pre q s b i * selectedTop a t h q i.1 i.2 := by
  unfold component
  rw [List.map_append,elem_append,elem_append,List.prod_append,List.prod_cons,List.prod_replicate,mul_pow]
  rw [region,sum_product]
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm (s:=range (b+1))]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  unfold rawExt selectedTop
  simp only [topElem,List.map_cons,List.map_replicate,pow_one]
  ring

def layerWeight (k g s u : ℕ) : ℚ := (g.choose u:ℚ)*(k.choose (s-u):ℚ)
def gridWeight (k g s b : ℕ) (i : ℕ×ℕ) := layerWeight k g s i.1 * layerWeight k g b i.2

theorem exterior_weight {σ : Type*} (pre : List (Poly σ)) (q g s b : ℕ) (i : ℕ×ℕ) :
    rawExt pre q s b i * (g.choose i.1:Poly σ)*(g.choose i.2:Poly σ) =
      C (gridWeight pre.length g s b i)*exterior pre q s b i := by
  have h₁ := recover_elem (pre.map (·^2)) (s-i.1)
  have h₂ := recover_elem pre (b-i.2)
  simp only [List.length_map] at h₁
  unfold rawExt gridWeight layerWeight exterior
  simp only [map_mul,map_natCast]
  rw [←h₁,←h₂]
  ring

private theorem gain_beyond {g q u v d L : ℕ} (h : L < d) :
    localGap g L d q u v = 0 := by
  unfold localGap TopHinge.gain
  rw [Nat.choose_eq_zero_of_lt h]
  simp only [Nat.cast_zero,zero_mul,zero_sub,neg_eq_zero]
  apply sum_eq_zero
  intro j _
  simp [Nat.choose_eq_zero_of_lt (show L-slots q j < d by omega)]

private theorem weight_outside {k g s b : ℕ} {i : ℕ×ℕ} (hi : i ∈ region s b)
    (hn : i ∉ grid k g s b) : gridWeight k g s b i = 0 := by
  have h := mem_product.mp hi
  have hu := mem_range_succ_iff.mp h.1
  have hv := mem_range_succ_iff.mp h.2
  rw [mem_grid] at hn
  by_cases hgu : i.1 ≤ g
  · by_cases hku : s-i.1 ≤ k
    · by_cases hgv : i.2 ≤ g
      · have hkv : k < b-i.2 := by omega
        simp [gridWeight,layerWeight,Nat.choose_eq_zero_of_lt hkv]
      · simp [gridWeight,layerWeight,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgv)]
    · simp [gridWeight,layerWeight,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hku)]
  · simp [gridWeight,layerWeight,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgu)]

/-- The condition used by the finite upper-set certificates and the
unrestricted analytic ranges. The weights are unnormalized counts. -/
def ComponentCertificate (k g q s b : ℕ) : Prop :=
  ∀ d ≤ q*g+2*s+b, UpperMass (grid k g s b) (fun i =>
    gridWeight k g s b i * localGap g (totalSlots q g i.1 i.2) d q i.1 i.2)

theorem component_gain_identity {σ : Type*} (pre : List (Poly σ)) (a z : Poly σ)
    (h q s b : ℕ) :
    let g := h+1
    let t := a+C (misses g)*z
    component q s b (pre++List.replicate g t) - component q s b (pre++a::List.replicate h (a+z)) =
      ∑ d ∈ range (q*g+2*s+b+1),
      (∑ i ∈ grid pre.length g s b,
        C (gridWeight pre.length g s b i * localGap g (totalSlots q g i.1 i.2) d q i.1 i.2) *
        exteriorTest pre a q g s b d i)*z^d := by
  let g := h+1
  let D := q*g+2*s+b
  let t := a+C (misses g)*z
  let R := region s b
  let W := gridWeight pre.length g s b
  let E := exterior pre q s b
  let L := fun i : ℕ×ℕ => totalSlots q g i.1 i.2
  let prob := fun i : ℕ×ℕ => fourMass g i.1 i.2
  have hL i (hi : i ∈ R) : L i ≤ D := by
    have h := mem_product.mp hi
    have hu := mem_range_succ_iff.mp h.1
    have hv := mem_range_succ_iff.mp h.2
    dsimp [L,D,totalSlots]; omega
  have hcond i (_hi : i ∈ R) j (_hj : j ∈ (univ : Finset (Bool×Bool))) :
      slots q j ≤ L i ∨ prob i j=0 := TopHinge.slots_le_or_zero _ _ _ _ (by dsimp [g]; omega) _
  have hex := grouped_gain_identity R univ W E (fun _ => slots q) prob a z (misses g) L D hL hcond
  have hrow (i : ℕ×ℕ) :
      rawExt pre q s b i*selectedTop t t h q i.1 i.2 -
      rawExt pre q s b i*selectedTop a (a+z) h q i.1 i.2 =
      C (W i)*E i*(t^(L i) -
        ∑ j, C (prob i j)*a^(slots q j)*(a+z)^(L i-slots q j)) := by
    rw [selectedTop_diag,selectedTop_old,←mul_sub,←mul_sub]
    rw [←exterior_weight pre q g s b i]
    dsimp [g,L]
    ring
  change component q s b (pre++List.replicate (h+1) t) - _ = _
  rw [List.replicate_succ,component_split,component_split,←sum_sub_distrib]
  rw [sum_congr rfl (fun i _ => hrow i),hex]
  apply sum_congr rfl
  intro d _
  congr 1
  change (∑ i ∈ R, C (W i * localGap g (L i) d q i.1 i.2)*(E i*a^(L i-d))) = _
  symm
  apply sum_subset_zero_on_sdiff
  · intro i hi
    obtain ⟨⟨hu,_,_⟩,⟨hv,_,_⟩⟩ := mem_grid.mp hi
    exact mem_product.mpr ⟨mem_range_succ_iff.mpr hu,mem_range_succ_iff.mpr hv⟩
  · intro i hi
    have hz : W i = 0 := weight_outside (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
    rw [hz,zero_mul,map_zero,zero_mul]
  · intro i _
    change C (W i*localGap g (L i) d q i.1 i.2)*exteriorTest pre a q g s b d i =
      C (W i*localGap g (L i) d q i.1 i.2)*(E i*a^(L i-d))
    by_cases hd : d ≤ L i
    · rw [show exteriorTest pre a q g s b d i = E i*a^(L i-d) from if_pos hd]
    · have hz := gain_beyond (g:=g) (q:=q) (u:=i.1) (v:=i.2) (Nat.lt_of_not_ge hd)
      rw [hz,mul_zero,map_zero,zero_mul,zero_mul]

theorem component_merge {σ : Type*} (pre : List (Poly σ)) (a z : Poly σ)
    (h q s b : ℕ) (hp : ∀ x ∈ pre, Positive x) (hb : ∀ x ∈ pre, Below x a)
    (ha : Positive a) (hz : Positive z) (cert : ComponentCertificate pre.length (h+1) q s b) :
    Below (component q s b (pre++a::List.replicate h (a+z)))
      (component q s b (pre++List.replicate (h+1) (a+C ((h:ℚ)/(h+1))*z))) := by
  rw [below_iff,←miss_ratio,component_gain_identity]
  apply Positive.sum
  intro d hd
  apply Positive.mul _ (hz.pow d)
  intro m
  rw [coeff_sum]
  simp only [coeff_C_mul]
  have H := weighted_sum_nonneg (cert d (mem_range_succ_iff.mp hd))
    (fun i _ => exteriorTest_positive pre a q (h+1) s b d i hp ha m)
    (exteriorTest_mono pre a q (h+1) s b d hp ha hb m)
  simpa only [mul_comm] using H

end MO121687.Full

end

section


namespace MO121687.Full
open MvPolynomial

/-- A local merge is required only while at least cut lower inputs remain. -/
def MergeUntil {σ : Type*} (n cut : ℕ) (F : List (Poly σ) → Poly σ) : Prop :=
  ∀ (pre : List (Poly σ)) (a z : Poly σ) (h : ℕ),
    pre.length+(h+1)=n → cut ≤ pre.length → 0<h →
    (∀ x ∈ pre, Positive x) → (∀ x ∈ pre, Below x a) → Positive a → Positive z →
    Below (F (pre++a::List.replicate h (a+z)))
      (F (pre++List.replicate (h+1) (a+C ((h:ℚ)/(h+1))*z)))

def TerminalBound {σ : Type*} (n r cut : ℕ) (F : List (Poly σ) → Poly σ) : Prop :=
  ∀ (pre : List (Poly σ)) (top : Poly σ) (h : ℕ), pre.length+h=n → pre.length=cut → 0<h →
    (∀ x∈pre, Positive x) → pre.Pairwise Below → (∀ x∈pre, Below x top) → Positive top →
    Below (F (pre++List.replicate h top))
      ((C (1/(n:ℚ))*(pre++List.replicate h top).sum)^r)

private theorem collapse_until {σ : Type*} {n r cut : ℕ} {F : List (Poly σ) → Poly σ}
    (step : MergeUntil n cut F) (terminal : TerminalBound n r cut F)
    (pre : List (Poly σ)) (top : Poly σ) (h : ℕ)
    (hn : pre.length+h=n) (hc : cut ≤ pre.length) (hh : 0<h) (ht : Positive top)
    (hp : ∀ x ∈ pre, Positive x) (hs : pre.Pairwise Below) (hb : ∀ x ∈ pre, Below x top) :
    Below (F (pre++List.replicate h top)) ((C (1/(n:ℚ))*(pre++List.replicate h top).sum)^r) := by
  induction pre using List.reverseRecOn generalizing top h with
  | nil => exact terminal [] top h hn (by simp at hc; simp [hc]) hh hp hs hb ht
  | append_singleton pre a ih =>
    by_cases he : (pre++[a]).length = cut
    · exact terminal _ _ _ hn he hh hp hs hb ht
    have hlen : (pre++[a]).length=pre.length+1 := by simp
    have pn : pre.length+(h+1)=n := by omega
    have pcut : cut ≤ pre.length := by omega
    have ha := hp a (by simp)
    have hba := hb a (by simp)
    have ppos : ∀ x∈pre, Positive x := fun x hx => hp x (by simp [hx])
    have hpa : ∀ x∈pre, Below x a :=
      fun x hx => (List.pairwise_append.mp hs).2.2 x hx a (by simp)
    let z := top-a
    let p : ℚ := (h:ℚ)/(h+1)
    let u := a+C p*z
    have hz : Positive z := (below_iff _ _).mp hba
    have hz' : Positive (C p*z) := (Positive.const (by dsimp [p]; positivity)).mul hz
    have hau : Below a u := by rw [below_iff]; simpa [u] using hz'
    have hstep := step pre a z h pn pcut hh ppos hpa ha hz
    have hadd : a+z=top := by dsimp [z]; ring
    rw [hadd] at hstep
    have H := ih u (h+1) pn pcut (by omega) (ha.add hz') ppos
      (List.pairwise_append.mp hs).1 (fun x hx => (hpa x hx).trans hau)
    have heq : ((pre++[a])++List.replicate h top).sum = (pre++List.replicate (h+1) u).sum := by
      have hh := merge_sum a z h
      rw [hadd] at hh
      change a+h • top = (h+1) • u at hh
      simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero,List.sum_replicate,add_assoc,hh]
    rw [heq]
    simpa [List.append_assoc] using hstep.trans H

/-- With cut=2 only the three-level endpoint needs a direct certificate;
the largest averaging group used has n-2 labels. -/
theorem global_average_until {σ : Type*} {n r cut : ℕ} {F : List (Poly σ) → Poly σ}
    (step : MergeUntil n cut F) (terminal : TerminalBound n r cut F)
    (xs : List (Poly σ)) (hlen : xs.length=n) (hcut : cut < n)
    (hp : ∀ x∈xs, Positive x) (hs : xs.Pairwise Below) :
    Below (F xs) ((C (1/(n:ℚ))*xs.sum)^r) := by
  induction xs using List.reverseRecOn with
  | nil => simp at hlen; omega
  | append_singleton pre a _ =>
    have hlen' : pre.length+1 = n := by simpa using hlen
    simpa only [List.replicate_one] using
      collapse_until step terminal pre a 1 hlen' (by omega) (by decide) (hp a (by simp))
        (fun x hx => hp x (by simp [hx])) (List.pairwise_append.mp hs).1
        (fun x hx => (List.pairwise_append.mp hs).2.2 x hx a (by simp))

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MvPolynomial

/-- The ordinary binomial polynomial for the repeated coordinates, with the
summand omitted when more distinguished coordinates were picked than allowed. -/
def tailTerm {R : Type*} [CommSemiring R] (h s l : ℕ) (c : R) : R :=
  if l ≤ s then (h.choose (s-l):R)*c^(s-l) else 0

def threeElem {R : Type*} [CommSemiring R] (h s : ℕ) (a b c : R) : R :=
  tailTerm h s 0 c + a * tailTerm h s 1 c + b * tailTerm h s 1 c +
    a*b * tailTerm h s 2 c

theorem elem_three {R : Type*} [CommSemiring R] (a b c : R) (h s : ℕ) :
    elem (a::b::List.replicate h c) s = threeElem h s a b c := by
  cases s with
  | zero => simp [threeElem,tailTerm]
  | succ s =>
    cases s with
    | zero => simp [threeElem,tailTerm,elem,elem_replicate]; ring
    | succ k =>
      simp [threeElem,tailTerm,elem,elem_replicate]
      ring

/-- Four indicator-indexed terms, as used by monomial certificates. -/
theorem threeElem_flags {R : Type*} [CommSemiring R] (a b c : R) (h s : ℕ) :
    threeElem h s a b c =
      ∑ i ∈ range 2, ∑ j ∈ range 2, a^i*b^j*tailTerm h s (i+j) c := by
  simp [threeElem,sum_range_succ]
  ring

end MO121687.Full

end

section


namespace MO121687.TopHinge

open Finset

theorem misses_nonneg (g : ℕ) (hg : 0<g) : 0 ≤ misses g := by
  have h : (1:ℚ) ≤ g := by exact_mod_cast hg
  exact sub_nonneg.mpr ((div_le_one (by positivity : (0:ℚ)<g)).mpr h)

private theorem nat_choose_three_rat (n : ℕ) :
    6 * (n.choose 3 : ℚ) = (n:ℚ)*(n-1)*(n-2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  norm_num [Nat.descFactorial_succ, Nat.factorial_succ] at h
  cases n with
  | zero => norm_num
  | succ n =>
    cases n with
    | zero => norm_num [Nat.choose]
    | succ n =>
      push_cast
      have hn : n *((n+1)*(n+2)) = 6*(n+2).choose 3 := by simpa using h
      have hr : (n:ℚ) *((n+1)*(n+2)) = 6*((n+2).choose 3:ℚ) := by exact_mod_cast hn
      linarith only [hr]

/-- Numerator for the probability of avoiding a color with 1 or 3 copies,
with k of the L slots left undrawn. -/
private def num (g u L k : ℚ) : ℚ :=
  (g-u)*k*(L-1)*(L-2) + u*k*(k-1)*(k-2)

private theorem num_step (g u d k : ℕ) (hg : 2≤g) (hu : u≤g)
    (hk : 1≤k) (hL : k + d = g+2*u) :
    (g:ℚ)*num g u (g+2*u) (k-1) ≤ (g-1)*num g u (g+2*u) k := by
  have HG : (2:ℚ) ≤ g := by exact_mod_cast hg
  have HU : (u:ℚ) ≤ g := by exact_mod_cast hu
  have HK : (1:ℚ) ≤ k := by exact_mod_cast hk
  have HL : (k:ℚ)+d=g+2*u := by exact_mod_cast hL
  by_cases hkg : k ≤ g
  · have HKG : (k:ℚ)≤g := by exact_mod_cast hkg
    have hf : 0 ≤ ((k:ℚ)-1)*(k-2) := by
      by_cases he : k=1
      · subst k; norm_num
      · exact mul_nonneg (by linarith) (by exact_mod_cast (show 0 ≤ (k:ℤ)-2 by omega))
    have hA := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr HKG)
        (sub_nonneg.mpr HU)) (show 0 ≤ (g:ℚ)+2*u-1 by linarith))
        (show 0 ≤ (g:ℚ)+2*u-2 by linarith)
    have hB := mul_nonneg (mul_nonneg (show (0:ℚ) ≤ u by positivity)
      (show (0:ℚ) ≤ 3*g-k by linarith)) hf
    unfold num
    linarith only [add_nonneg hA hB]
  · have h1 : (0:ℚ)≤2*u-d := by exact_mod_cast (show (0:ℤ)≤2*u-d by omega)
    have h2 : (0:ℚ)≤4*u-d-3 := by exact_mod_cast (show (0:ℤ)≤4*u-d-3 by omega)
    have ha := mul_nonneg (mul_nonneg (show (0:ℚ)≤g by positivity)
        (show 0≤(g:ℚ)-1 by linarith)) (show 0≤(g:ℚ)-2 by linarith)
    have hb := mul_nonneg (mul_nonneg (show (0:ℚ)≤u by positivity) h1) h2
    have H := mul_nonneg (show (0:ℚ)≤d by positivity) (add_nonneg ha hb)
    have hk' : (k:ℚ)=g+2*u-d := by linarith
    rw [hk']
    unfold num
    linarith only [H]

private theorem num_bound (g u d : ℕ) (hg : 2≤g) (hu : u≤g) (hd : d≤g+2*u) :
    num g u (g+2*u) (g+2*u-d : ℕ) ≤
      num g u (g+2*u) (g+2*u) * (misses g)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    let k := g+2*u-d
    have hk : 0<k := by dsimp [k]; omega
    have hstep := num_step g u d k hg hu hk (by dsimp [k]; omega)
    have hcast : ((g+2*u-(d+1):ℕ):ℚ) = (k:ℚ)-1 := by
      rw [show g+2*u-(d+1)=k-1 by dsimp [k]; omega, Nat.cast_sub hk]; simp
    rw [hcast]
    calc
      _ ≤ num g u (g+2*u) k * misses g := by
        apply (le_of_mul_le_mul_left _ (by positivity : 0<(g:ℚ)))
        have ha : (g:ℚ)*misses g = g-1 := by
          unfold misses hit
          field_simp
        calc
          _ ≤ _ := hstep
          _ = _ := by rw [← ha]; ring
      _ ≤ _ := by
        rw [pow_succ, ←mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih (by omega)) (misses_nonneg _ (by omega))


/-- A single uniformly selected layer, after removal of one distinguished color. -/
def singleGain (g v d : ℕ) : ℚ :=
  (1-(v:ℚ)/g)*(v.choose d:ℚ) + ((v:ℚ)/g)*((v-1).choose d:ℚ)

/-- The layer placing one copy on every color and two extra copies on u colors. -/
def coreGain (g u d : ℕ) : ℚ :=
  (1-(u:ℚ)/g)*((g+2*u-1).choose d:ℚ) + ((u:ℚ)/g)*((g+2*u-3).choose d:ℚ)

private theorem miss_bernoulli (g d : ℕ) (hg : 0<g) :
    1-(d:ℚ)/g ≤ (misses g)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      _ ≤ (1-(d:ℚ)/g)*misses g := by
        unfold misses hit
        push_cast
        field_simp
        linarith only [show (0:ℚ)≤d by positivity]
      _ ≤ _ := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (misses_nonneg _ hg)

theorem singleGain_le (g v d : ℕ) (hg : 0<g) :
    singleGain g v d ≤ (v.choose d:ℚ)*(misses g)^d := by
  by_cases hd : d≤v
  · have hnat := disjoint_choose v 1 d
    simp only [Nat.choose_one_right] at hnat
    have h : (v:ℚ)*((v-1).choose d:ℚ) = (v.choose d:ℚ)*(v-d) := by
      rw [← Nat.cast_sub hd]
      exact_mod_cast hnat
    have eqn : singleGain g v d = (v.choose d:ℚ)*(1-d/g) := by
      unfold singleGain
      field_simp
      linear_combination h
    rw [eqn]
    exact mul_le_mul_of_nonneg_left (miss_bernoulli g d hg) (Nat.cast_nonneg _)
  · simp [singleGain, Nat.choose_eq_zero_of_lt (show v<d by omega),
      Nat.choose_eq_zero_of_lt (show v-1<d by omega)]

theorem coreGain_le (g u d : ℕ) (hg : 2≤g) (hu : u≤g) :
    coreGain g u d ≤ ((g+2*u).choose d:ℚ)*(misses g)^d := by
  by_cases hd : d≤g+2*u
  swap
  · simp [coreGain, Nat.choose_eq_zero_of_lt (show g+2*u<d by omega),
      Nat.choose_eq_zero_of_lt (show g+2*u-1<d by omega),
      Nat.choose_eq_zero_of_lt (show g+2*u-3<d by omega)]
  by_cases huz : u=0
  · subst u
    have h := singleGain_le g g d (by omega)
    simpa [singleGain,coreGain, div_self (by positivity : (g:ℚ)≠0)] using h
  let L := g+2*u
  have Ldef : (L:ℚ)=g+2*u := by dsimp [L]; push_cast; rfl
  have hL : (2:ℚ)<L := by exact_mod_cast (show 2<L by dsimp [L]; omega)
  have hg' : (0:ℚ)<g := by positivity
  have hpos : 0 < (g:ℚ)*L*(L-1)*(L-2) := by
    apply mul_pos (mul_pos (mul_pos hg' (by linarith)) (by linarith)) (by linarith)
  have H := num_bound g u d hg hu hd
  have hchoose (c : ℕ) : (L.choose c:ℚ)*((L-c).choose d:ℚ) =
      (L.choose d:ℚ)*((L-d).choose c:ℚ) := by exact_mod_cast disjoint_choose L c d
  have hone := hchoose 1
  simp only [Nat.choose_one_right] at hone
  have hthree : (L:ℚ)*(L-1)*(L-2)*((L-3).choose d:ℚ) =
      (L.choose d:ℚ)*(L-d:ℕ)*((L-d:ℕ)-1:ℚ)*((L-d:ℕ)-2:ℚ) := by
    rw [← nat_choose_three_rat L]
    calc
      _ = (L.choose d:ℚ)*(6*((L-d).choose 3:ℚ)) := by linear_combination 6 * hchoose 3
      _ = _ := by rw [nat_choose_three_rat]; ring
  have hid : (g:ℚ)*L*(L-1)*(L-2)*coreGain g u d =
      (L.choose d:ℚ)*num g u L (L-d:ℕ) := by
    unfold coreGain
    change (g:ℚ)*L*(L-1)*(L-2)*((1-(u:ℚ)/g)*((L-1).choose d:ℚ) +
      ((u:ℚ)/g)*((L-3).choose d:ℚ)) = _
    unfold num
    field_simp
    linear_combination (g-u)*(L-1)*(L-2)*hone + u*hthree
  have H' : num g u L (L-d:ℕ) ≤ ((g:ℚ)*L*(L-1)*(L-2))*(misses g)^d := by
    have lhs : num g u L (L-d:ℕ) ≤ num g u L L * (misses g)^d := by
      convert H using 1 <;> rw [Ldef]
    rw [show num g u L L = (g:ℚ)*L*(L-1)*(L-2) from by unfold num; ring] at lhs
    exact lhs
  apply le_of_mul_le_mul_left _ hpos
  rw [hid]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left H' (show 0≤(L.choose d:ℚ) by positivity)
    _ = _ := by dsimp [L]; ring


/-- Coefficient convolution for two independent layers. Atoms whose number of
removed slots exceeds the layer length are permitted when their weights vanish. -/
theorem gain_independent_layers {A B : Type*} [Fintype A] [Fintype B]
    (w : A → ℚ) (t : B → ℚ) (a : A → ℕ) (b : B → ℕ) (L N d : ℕ)
    (ha : ∀ i, a i ≤ L ∨ w i = 0) (hb : ∀ j, b j ≤ N ∨ t j = 0) :
    gain univ (fun z : A × B => w z.1*t z.2) (fun z => a z.1+b z.2) (L+N) d =
      ∑ ij ∈ antidiagonal d, gain univ w a L ij.1 * gain univ t b N ij.2 := by
  classical
  have hv (i : A) (j : B) :
      w i*t j*((L+N-(a i+b j)).choose d:ℚ) =
        ∑ ij ∈ antidiagonal d, (w i*((L-a i).choose ij.1:ℚ))*
          (t j*((N-b j).choose ij.2:ℚ)) := by
    rcases ha i with ha | hw
    swap
    · simp [hw]
    rcases hb j with hb | ht
    swap
    · simp [ht]
    rw [show L+N-(a i+b j)=(L-a i)+(N-b j) by omega, Nat.add_choose_eq]
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun ij _ => by ring
  simp only [gain,Fintype.sum_prod_type]
  simp_rw [hv]
  calc
    _ = ∑ ij ∈ antidiagonal d, ∑ i, ∑ j, (w i*((L-a i).choose ij.1:ℚ))*
          (t j*((N-b j).choose ij.2:ℚ)) := by
            conv_rhs => rw [sum_comm]
            apply sum_congr rfl
            intro i hi
            rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro ij hij
      rw [sum_mul]
      exact sum_congr rfl fun i _ => (mul_sum ..).symm

theorem qOne_gain_convolution (g u v d : ℕ) (hg : 2≤g) :
    gain univ (fourMass g u v) (slots 1) (g+2*u+v) d =
      ∑ ij ∈ antidiagonal d, coreGain g u ij.1 * singleGain g v ij.2 := by
  have ha (i : Bool) : 1+2*i.toNat ≤ g+2*u ∨ bernMass g u i=0 := by
    cases i <;> by_cases hu : u=0 <;> simp [bernMass,hu] <;> omega
  have hb (i : Bool) : i.toNat ≤ v ∨ bernMass g v i=0 := by
    cases i <;> by_cases hv : v=0 <;> simp [bernMass,hv]
    omega
  rw [show gain univ (fourMass g u v) (slots 1) (g+2*u+v) d =
      ∑ ij ∈ antidiagonal d, gain univ (bernMass g u) (fun i => 1+2*i.toNat) (g+2*u) ij.1 *
        gain univ (bernMass g v) Bool.toNat v ij.2 from
      gain_independent_layers _ _ _ _ _ _ _ ha hb]
  apply sum_congr rfl
  intro ij hij
  simp [gain, bernMass, coreGain, singleGain]
  ring

/-- The complete q=1 pointwise estimate. The proof covers all group sizes
uniformly by adjacent-degree contraction and independent-layer convolution. -/
theorem qOne_localGap_nonneg (g u v d : ℕ) (hg : 2≤g) (hu : u≤g) (hv : v≤g) :
    0 ≤ localGap g (g+2*u+v) d 1 u v := by
  unfold localGap
  apply sub_nonneg.mpr
  rw [qOne_gain_convolution _ _ _ _ hg]
  have HG : (0:ℚ)<g := by positivity
  have HV : (v:ℚ)≤g := by exact_mod_cast hv
  have Hm := misses_nonneg g (by omega)
  have hvp (k : ℕ) : 0≤singleGain g v k := by
    have h : 0≤1-(v:ℚ)/g := sub_nonneg.mpr ((div_le_one HG).mpr HV)
    unfold singleGain
    positivity
  calc
    _ ≤ ∑ ij ∈ antidiagonal d, (((g+2*u).choose ij.1:ℚ)*(misses g)^ij.1)*
          ((v.choose ij.2:ℚ)*(misses g)^ij.2) := by
            apply sum_le_sum
            intro ij hij
            exact mul_le_mul (coreGain_le _ _ _ hg hu) (singleGain_le _ _ _ (by omega))
              (hvp _) (by positivity)
    _ = _ := by
      rw [Nat.add_choose_eq, Nat.cast_sum, sum_mul]
      apply sum_congr rfl
      intro ij hij
      have h := mem_antidiagonal.mp hij
      rw [← h, pow_add, Nat.cast_mul]
      ring

end MO121687.TopHinge

end

section


namespace MO121687.Full
open Finset MvPolynomial

def baseSlots (n s : ℕ) := 2*(n-1-s)
def baseline (n s : ℕ) := baseSlots n s / n
def singletons (n s : ℕ) := baseSlots n s % n

noncomputable def profile {σ : Type*} (n s : ℕ) (xs : List (Poly σ)) : Poly σ :=
  C (1/(n.choose (singletons n s):ℚ)) * component (baseline n s) s (singletons n s) xs

/-- All proper subsets grouped by cardinality, together with the second
empty-subset contribution from the full set. -/
noncomputable def mixture {σ : Type*} (n : ℕ) (xs : List (Poly σ)) : Poly σ :=
  C ((1/2:ℚ)^n) * (profile n 0 xs + ∑ s ∈ range n, profile n s xs)

theorem profile_three {σ : Type*} (n h s : ℕ) (a b c : Poly σ) :
    profile n s (a::b::List.replicate h c) =
      C (1/(n.choose (singletons n s):ℚ)) *
        ((a*b*c^h)^(baseline n s) * threeElem h s (a^2) (b^2) (c^2) *
          threeElem h (singletons n s) a b c) := by
  simp only [profile,component,List.prod_cons,List.prod_replicate,List.map_cons,List.map_replicate,
    elem_three,mul_assoc]

theorem qOne_cert (k g s b : ℕ) (hg : 2≤g) : ComponentCertificate k g 1 s b := by
  intro d _ t ht _
  apply sum_nonneg
  intro i hi
  obtain ⟨⟨_,hu,_⟩,⟨_,hv,_⟩⟩ := mem_grid.mp (ht hi)
  apply mul_nonneg
  · dsimp [gridWeight,layerWeight]; positivity
  · simpa [totalSlots] using TopHinge.qOne_localGap_nonneg g i.1 i.2 d hg hu hv

theorem Below.add {σ : Type*} {p q u v : Poly σ} (h : Below p q) (g : Below u v) :
    Below (p+u) (q+v) := fun m => by simpa only [coeff_add] using add_le_add (h m) (g m)

theorem Below.sum {σ ι : Type*} (S : Finset ι) {f g : ι → Poly σ} (h : ∀ i∈S, Below (f i) (g i)) :
    Below (∑ i∈S,f i) (∑ i∈S,g i) := fun m => by
  simp only [coeff_sum]
  exact sum_le_sum fun i hi => h i hi m

theorem Below.scale {σ : Type*} {p q : Poly σ} {c : ℚ} (h : Below p q) (hc : 0 ≤ c) :
    Below (C c*p) (C c*q) := by simpa only [mul_comm] using h.mul_right (Positive.const hc)

/-- The only arithmetic hypothesis needed by componentwise top merges for
the entire rounded polynomial. Baseline-one profiles are closed analytically. -/
def ZeroCertificates (n cut : ℕ) : Prop :=
  ∀ k g s : ℕ, k+g=n → cut≤k → 2≤g → s<n → baseline n s=0 →
    ComponentCertificate k g 0 s (singletons n s)

theorem mixture_merge {σ : Type*} (n cut : ℕ) (hn : 0<n) (cert : ZeroCertificates n cut) :
    MergeUntil n cut (mixture (σ:=σ) n) := by
  intro pre a z h hlen hcut hh hpos hmax ha hz
  apply Below.scale _ (by positivity)
  have H (s : ℕ) (hs : s<n) :
      Below (profile n s (pre++a::List.replicate h (a+z)))
        (profile n s (pre++List.replicate (h+1) (a+C ((h:ℚ)/(h+1))*z))) := by
    apply Below.scale _ (by positivity)
    apply component_merge _ _ _ _ _ _ _ hpos hmax ha hz
    have hq : baseline n s < 2 := by
      rw [baseline,Nat.div_lt_iff_lt_mul hn]
      dsimp [baseSlots]; omega
    by_cases hzero : baseline n s = 0
    · rw [hzero]; exact cert _ _ _ hlen hcut (by omega) hs hzero
    · rw [show baseline n s = 1 by omega]
      exact qOne_cert _ _ _ _ (by omega)
  exact (H 0 hn).add (Below.sum _ (fun s hs => H s (mem_range.mp hs)))

private theorem sum_proper {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Finset (Fin n) → α) :
    (∑ t ∈ (univ : Finset (Finset (Fin n))).erase univ, f t) =
      ∑ s∈range n, ∑ t ∈ (univ : Finset (Fin n)).powersetCard s, f t := by
  classical
  let S : Finset (Finset (Fin n)) := univ.erase univ
  have hcard (i : Finset (Fin n)) (hi : i ∈ S) : i.card < n := by
    simpa using Finset.card_lt_card (ssubset_of_subset_of_ne (subset_univ i) (mem_erase.mp hi).1)
  rw [← sum_fiberwise_of_maps_to (s:=S) (t:=range n)
    (g:=Finset.card) (fun i hi => mem_range.mpr (hcard i hi)) f]
  apply sum_congr rfl
  intro s hs
  congr 1
  ext t
  simp only [S,mem_filter,mem_erase,mem_univ,true_and,and_true,mem_powersetCard,subset_univ]
  constructor
  · exact And.right
  · intro ht
    refine ⟨?_,ht⟩
    rintro rfl
    have := mem_range.mp hs
    simp at ht; omega

/-- The expression before folding, identical to the contribution in R1.H2
for every proper subset. -/
noncomputable def rawRounded {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (t : Finset (Fin n)) :=
  (∏ i∈t,A i)^2 * (∏ i,A i)^(baseline n t.card) *
    (C (1/(n.choose (singletons n t.card):ℚ)) *
      ∑ T∈(univ : Finset (Fin n)).powersetCard (singletons n t.card), ∏ i∈T,A i)

theorem profile_eq_subset_sum {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (s : ℕ) :
    profile n s (List.ofFn A) =
    ∑ t ∈ (univ : Finset (Fin n)).powersetCard s, rawRounded A t := by
  classical
  rw [profile,component,List.prod_ofFn,List.map_ofFn,elem_ofFn,elem_ofFn]
  calc
    _ = ∑ t ∈ (univ : Finset (Fin n)).powersetCard s, (∏ i∈t,A i)^2 *
        (∏ i,A i)^(baseline n s) * (C (1/(n.choose (singletons n s):ℚ)) *
        ∑ T∈(univ : Finset (Fin n)).powersetCard (singletons n s), ∏ i∈T,A i) := by
      rw [←sum_mul,←sum_mul]
      simp only [Function.comp_apply,Finset.prod_pow]
      ring
    _ = _ := by
      apply sum_congr rfl
      intro t ht
      rw [rawRounded,(mem_powersetCard.mp ht).2]

/-- Exact algebraic bridge to the originally indexed rounded H2 polynomial. -/
theorem mixture_eq_indexed {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) :
    mixture n (List.ofFn A) = C ((1/2:ℚ)^n) *
      ∑ S : Finset (Fin n), rawRounded A (if S=univ then ∅ else S) := by
  classical
  unfold mixture
  congr 1
  let f (S : Finset (Fin n)) := rawRounded A (if S=univ then ∅ else S)
  change _ = ∑ S, f S
  rw [←sum_erase_add _ f (mem_univ univ),add_comm _ (f univ)]
  congr 1
  · simp [f,profile_eq_subset_sum]
  · rw [sum_proper]
    apply sum_congr rfl
    intro s hs
    rw [profile_eq_subset_sum]
    apply sum_congr rfl
    intro t ht
    have hn : t ≠ univ := by
      rintro rfl
      have h := (mem_powersetCard.mp ht).2
      simp at h
      have := mem_range.mp hs
      omega
    simp [f,hn]

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MvPolynomial

theorem profile_diag {σ : Type*} {n s : ℕ} (hn : 0<n) (hs : s<n) (u : Poly σ) :
    profile n s (List.replicate n u) = (n.choose s:Poly σ)*u^(2*n-2) := by
  let q := baseline n s
  let b := singletons n s
  have hbn : b<n := Nat.mod_lt _ hn
  have hsum : n*q+2*s+b = 2*n-2 := by
    have h : n*q+b=baseSlots n s := Nat.div_add_mod _ _
    dsimp [baseSlots] at h
    omega
  have hne : (n.choose b:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hbn.le).ne'
  have hc : C (1/(n.choose b:ℚ))*(n.choose b:Poly σ)=1 := by
    rw [←MvPolynomial.C_eq_coe_nat,←map_mul]
    simp [hne]
  simp only [profile,component,List.prod_replicate,List.map_replicate,elem_replicate]
  change C (1/(n.choose b:ℚ))*((u^n)^q*((n.choose s:Poly σ)*(u^2)^s)*
    ((n.choose b:Poly σ)*u^b)) = _
  rw [←hsum,pow_add,pow_add,pow_mul,pow_mul]
  calc
    _ = (C (1/(n.choose b:ℚ))*(n.choose b:Poly σ))*((n.choose s:Poly σ)*
      (((u^n)^q*(u^2)^s)*u^b)) := by ring
    _ = _ := by rw [hc,one_mul]

theorem mixture_diag {σ : Type*} {n : ℕ} (hn : 0<n) (u : Poly σ) :
    mixture n (List.replicate n u)=u^(2*n-2) := by
  rw [mixture,profile_diag hn hn]
  rw [sum_congr rfl (fun s hs => profile_diag hn (mem_range.mp hs) u)]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul]
  rw [←sum_mul]
  have h : 1 + (∑ s∈range n,n.choose s) = 2^n := by
    have hh := Nat.sum_range_choose n
    rw [sum_range_succ,Nat.choose_self] at hh
    omega
  have h' : (1:Poly σ) + (∑ s∈range n,(n.choose s:Poly σ)) = (2:Poly σ)^n := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun t : ℕ => (t:Poly σ)) h
  have he (p z : Poly σ) : z+p*z=(1+p)*z := by ring
  rw [he,h',←mul_assoc,←map_ofNat C 2,←map_pow,←map_mul,←mul_pow]
  norm_num

private theorem aeval_elem {σ τ : Type*} (f : σ → Poly τ) (xs : List (Poly σ)) (s : ℕ) :
    aeval f (elem xs s) = elem (xs.map (aeval f)) s := by
  induction xs generalizing s with
  | nil => cases s <;> simp [elem]
  | cons x xs ih => cases s <;> simp [elem,ih]

theorem mixture_subst {σ τ : Type*} (f : σ → Poly τ) (n : ℕ) (xs : List (Poly σ)) :
    aeval f (mixture n xs) = mixture n (xs.map (aeval f)) := by
  have h (s : ℕ) : aeval f (profile n s xs) = profile n s (xs.map (aeval f)) := by
    simp [profile,component,map_list_prod,aeval_elem,List.map_map,Function.comp_def]
  simp [mixture,h]

noncomputable def shape3 {σ : Type*} (n : ℕ) (a b c : Poly σ) :=
  a::(a+b)::List.replicate (n-2) (a+b+c)

/-- A single three-variable coefficient comparison, sufficient for every
ordered terminal chain with two exceptional terms. -/
def Endpoint (n : ℕ) : Prop :=
  let xs := shape3 n (X (0:Fin 3)) (X (1:Fin 3)) (X (2:Fin 3))
  Below (mixture n xs) ((C (1/(n:ℚ))*xs.sum)^(2*n-2))

theorem endpoint_terminal {σ : Type*} {n : ℕ} (hn : 2<n) (endpoint : Endpoint n) :
    TerminalBound n (2*n-2) 2 (mixture (σ:=σ) n) := by
  intro pre top h hlen hcut hh hp hs hb ht
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hcut
  have hlen' : 2+h=n := by simpa using hlen
  have hh' : n-2=h := by omega
  have ha := hp a (by simp)
  have hab : Below a b := by simpa using hs
  have hbt := hb b (by simp)
  let f : Fin 3 → Poly σ := fun i => if i=0 then a else if i=1 then b-a else top-b
  have hf (i : Fin 3) : Positive (f i) := by
    dsimp [f]
    split
    · exact ha
    · split
      · exact (below_iff _ _).mp hab
      · exact (below_iff _ _).mp hbt
  have B := endpoint.subst f hf
  have hx : (shape3 n (X (0:Fin 3)) (X (1:Fin 3)) (X (2:Fin 3))).map (aeval f) =
      [a,b]++List.replicate h top := by
    simp [shape3,f,hh',show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  rw [mixture_subst,hx,map_pow,map_mul,aeval_C,map_list_sum,hx] at B
  exact B

/-- The exact indexed rounded comparison in R1.H2, in arbitrary target
variables. The small and large local certificates may be supplied independently. -/
theorem h2_from_certificates {σ : Type*}
    (four : ∀ (A : Fin 4 → Poly σ), (∀ i, Positive (A i)) →
      (∀ i j, i≤j → Below (A i) (A j)) →
      Below (mixture 4 (List.ofFn A)) ((C (1/4:ℚ)*∑ i,A i)^6))
    (small : ∀ n, 5≤n → n<40 → ZeroCertificates n 2)
    (ends : ∀ n, 4≤n → n<40 → Endpoint n)
    (large : ∀ n, 40≤n → ZeroCertificates n 0)
    (n : ℕ) (hn : 4≤n) (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hs : ∀ i j, i≤j → Below (A i) (A j)) :
    Below (C ((1/2:ℚ)^n)* ∑ S : Finset (Fin n), rawRounded A (if S=univ then ∅ else S))
      ((C (1/(n:ℚ))*∑ i,A i)^(2*n-2)) := by
  by_cases hn4 : n=4
  · subst n
    rw [←mixture_eq_indexed]
    exact four A hp hs
  let xs := List.ofFn A
  have hlen : xs.length=n := List.length_ofFn
  have hpos : ∀ x∈xs, Positive x := by
    simpa [xs] using hp
  have hord : xs.Pairwise Below := List.pairwise_ofFn.mpr fun _ _ hij => hs _ _ hij.le
  rw [←mixture_eq_indexed,←List.sum_ofFn]
  by_cases hsmall : n<40
  · exact global_average_until (mixture_merge _ _ (by omega) (small n (by omega) hsmall))
      (endpoint_terminal (by omega) (ends n hn hsmall)) xs hlen (by omega) hpos hord
  · have step := mixture_merge (σ:=σ) _ _ (by omega) (large n (by omega))
    exact global_average (fun pre a z h hn hh => step pre a z h hn (by omega) hh)
      (mixture_diag (by omega)) xs hlen (by omega) hpos hord

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MvPolynomial

noncomputable def fourList : List (Poly (Fin 4)) :=
  let a := X (0:Fin 4)
  let b := a+X 1
  let c := b+X 2
  [a,b,c,c+X 3]

/-- The finite certificate consists of 84 coefficients of a homogeneous
quartic-variable polynomial of degree six. -/
def EndpointFour : Prop :=
  Below (mixture 4 fourList) ((C (1/4:ℚ)*fourList.sum)^6)

theorem endpointFour_apply {σ : Type*} (endpoint : EndpointFour) (A : Fin 4 → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤j → Below (A i) (A j)) :
    Below (mixture 4 (List.ofFn A)) ((C (1/4:ℚ)*∑ i,A i)^6) := by
  let f (i : Fin 4) := if i=0 then A 0 else if i=1 then A 1-A 0 else
    if i=2 then A 2-A 1 else A 3-A 2
  have hf (i : Fin 4) : Positive (f i) := by
    dsimp [f]
    split
    · exact hp 0
    · split
      · exact (below_iff _ _).mp (hchain 0 1 (by decide))
      · split
        · exact (below_iff _ _).mp (hchain 1 2 (by decide))
        · exact (below_iff _ _).mp (hchain 2 3 (by decide))
  have H := endpoint.subst f hf
  have hlist : fourList.map (aeval f) = List.ofFn A := by
    simp [fourList,f,List.ofFn_succ,
      show (1:Fin 4) ≠ 0 by decide,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
      show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]
  rw [mixture_subst,hlist,map_pow,map_mul,aeval_C,map_list_sum,hlist,List.sum_ofFn] at H
  exact H

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MvPolynomial

private theorem pow_below {σ : Type*} {x y : Poly σ} (hx : Positive x) (hy : Positive y)
    (h : Below x y) (k : ℕ) : Below (x^k) (y^k) := by
  induction k with
  | zero => exact Below.refl _
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (ih.mul_right hx).trans (by simpa [mul_comm] using h.mul_right (hy.pow k))

/-- Positive differences of two ordered powers prove one symmetric
degree-preserving transfer without any general Muirhead machinery. -/
theorem transfer_pair {σ : Type*} (x y : Poly σ) (l d : ℕ)
    (hx : Positive x) (hy : Positive y) (h : Below x y ∨ Below y x) :
    Below (x^(l+d+1)*y^(l+1)+y^(l+d+1)*x^(l+1))
      (x^(l+d+2)*y^l+y^(l+d+2)*x^l) := by
  have H (a b : Poly σ) (ha : Positive a) (hb : Positive b) (hab : Below a b) :
      Positive ((b-a)*(b^(d+1)-a^(d+1))) :=
    ((below_iff _ _).mp hab).mul ((below_iff _ _).mp (pow_below ha hb hab (d+1)))
  have hpos : Positive ((y-x)*(y^(d+1)-x^(d+1))) := by
    rcases h with h|h
    · exact H x y hx hy h
    · convert H y x hy hx h using 1; ring
  rw [below_iff]
  convert ((hx.mul hy).pow l).mul hpos using 1
  simp only [pow_add,pow_one,pow_two,mul_pow]
  ring

abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)
noncomputable def orbitTerm {n : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (e : Fin n → ℕ) (p : PermN n) := ∏ i, (A (p i))^(e i)

noncomputable def orbitSum {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (e : Fin n → ℕ) :=
  ∑ p : PermN n, orbitTerm A e p

def move {n : ℕ} (e : Fin n → ℕ) (i j : Fin n) :=
  Function.update (Function.update e i (e i-1)) j (e j+1)

private theorem pair_prod {n : ℕ} {R : Type*} [CommMonoid R] (f : Fin n → R)
    {i j : Fin n} (h : i≠j) :
    (∏ k,f k) = (∏ k ∈ (univ.erase i).erase j,f k) * (f i*f j) := by
  rw [← prod_erase_mul _ f (mem_univ i),
    ← prod_erase_mul _ f (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  ac_rfl

private theorem sum_swap {n : ℕ} {R : Type*} [AddCommMonoid R] (f : PermN n → R)
    (i j : Fin n) : (∑ p : PermN n, f (p * Equiv.swap i j)) = ∑ p, f p := by
  exact Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) f

theorem orbit_transfer {n : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤j → Below (A i) (A j))
    (e : Fin n → ℕ) (i j : Fin n) (hgap : e j+2 ≤ e i) :
    Below (orbitSum A (move e i j)) (orbitSum A e) := by
  classical
  have hij : i≠j := by rintro rfl; omega
  let t := Equiv.swap i j
  let s : Finset (Fin n) := (univ.erase i).erase j
  have pair (p : PermN n) : Below
      (orbitTerm A (move e i j) p + orbitTerm A (move e i j) (p*t))
      (orbitTerm A e p + orbitTerm A e (p*t)) := by
    let x := A (p i)
    let y := A (p j)
    let l := e j
    let d := e i-e j-2
    let rest := ∏ k∈s,(A (p k))^(e k)
    have he : e i=l+d+2 := by dsimp [l,d]; omega
    have he' : e i-1=l+d+1 := by omega
    have hm : move e i j i=l+d+1 := by simp [move,hij,he']
    have hm' : move e i j j=l+1 := by simp [move,l]
    have H (v : Fin n → ℕ) (hv : ∀ k∈s, v k = e k) :
        orbitTerm A v p = rest*(x^(v i)*y^(v j)) ∧
        orbitTerm A v (p*t) = rest*(y^(v i)*x^(v j)) := by
      have hrest : (∏ k∈s,(A (p k))^(v k)) = rest :=
        prod_congr rfl fun k hk => by rw [hv k hk]
      have hswap : (∏ k∈s,(A ((p*t) k))^(v k)) = rest := by
        apply prod_congr rfl
        intro k hk
        obtain ⟨hkj,hki,_⟩ := (show k ≠ j ∧ k ≠ i ∧ k∈(univ:Finset (Fin n)) from
          by simpa only [s,mem_erase] using hk)
        simp [t,Equiv.swap_apply_of_ne_of_ne hki hkj,hv k hk]
      constructor
      · exact (pair_prod _ hij).trans (by rw [hrest])
      · exact (pair_prod _ hij).trans (by rw [hswap]; simp [t,x,y])
    have H₀ := H e (fun _ _ => rfl)
    have H₁ := H (move e i j) (fun k hk => by
      obtain ⟨hkj,hki,_⟩ := (show k ≠ j ∧ k ≠ i ∧ k∈(univ:Finset (Fin n)) from
        by simpa only [s,mem_erase] using hk)
      simp [move,hki,hkj])
    have hr : Positive rest := Positive.prod _ _ fun k _ => (hp _).pow _
    have ord : Below x y ∨ Below y x := (le_total (p i) (p j)).imp (hchain _ _) (hchain _ _)
    have B := (transfer_pair x y l d (hp _) (hp _) ord).mul_right hr
    rw [H₁.1,H₁.2,H₀.1,H₀.2,hm,hm',he]
    simpa only [add_mul,mul_comm rest] using B
  intro m
  have H := sum_le_sum (fun p (_ : p ∈ (univ:Finset (PermN n))) => pair p m)
  simp only [coeff_add,sum_add_distrib] at H
  rw [sum_swap (fun p => (orbitTerm A (move e i j) p).coeff m) i j,
    sum_swap (fun p => (orbitTerm A e p).coeff m) i j] at H
  simp only [orbitSum,coeff_sum]
  linarith

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MvPolynomial

private theorem sum_pair {n : ℕ} (f : Fin n → ℕ) {i j : Fin n} (h : i≠j) :
    (∑ k,f k) = (∑ k ∈ (univ.erase i).erase j,f k) + (f i+f j) := by
  rw [←sum_erase_add _ f (mem_univ i), ←sum_erase_add _ f (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  omega

private theorem move_pair {n : ℕ} (f : ℕ → ℕ) (e : Fin n → ℕ) {i j : Fin n} (h : i≠j) :
    (∑ k, f (move e i j k)) =
      (∑ k∈(univ.erase i).erase j,f (e k)) + (f (e i-1) + f (e j+1)) := by
  rw [sum_pair _ h]
  congr 1
  · apply sum_congr rfl
    intro k hk
    obtain ⟨hkj,hki,_⟩ := (show k ≠ j ∧ k ≠ i ∧ k∈(univ:Finset (Fin n)) from
      by simpa only [mem_erase] using hk)
    simp [move,hki,hkj]
  · simp [move,h]

private theorem both_sides {n r : ℕ} (e : Fin n → ℕ) (hm : ∑ k,e k = n*r)
    (hne : ¬ ∀ i, e i = r) : (∃ i, r<e i) ∧ ∃ j, e j<r := by
  classical
  obtain ⟨k,hk⟩ := not_forall.mp hne
  have hconst : ∑ _ : Fin n, r = n*r := by simp
  constructor
  · by_contra! h
    have hs := sum_lt_sum (g:=fun _ : Fin n => r) (s:=univ) (fun i _ => h i)
      ⟨k,mem_univ k,lt_of_le_of_ne (h k) hk⟩
    omega
  · by_contra! h
    have hs := sum_lt_sum (f:=fun _ : Fin n => r) (s:=univ) (fun i _ => h i)
      ⟨k,mem_univ k,lt_of_le_of_ne (h k) (Ne.symm hk)⟩
    omega

/-- Any exponent vector with average r dominates the balanced orbit. -/
theorem orbit_balanced {n : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤j → Below (A i) (A j))
    (r : ℕ) (e : Fin n → ℕ) (hm : ∑i,e i=n*r) :
    Below (orbitSum A (fun _=>r)) (orbitSum A e) := by
  classical
  by_cases he : ∀ i, e i=r
  · rw [show e=(fun _=>r) from funext he]; exact Below.refl _
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := both_sides e hm he
  have hij : i≠j := by rintro rfl; omega
  have hsum : ∑ k, move e i j k = n*r := by
    have h := move_pair id e hij
    simp only [id_eq] at h
    rw [h,←hm,sum_pair e hij]
    omega
  have hdec : (∑ k,(move e i j k-r)) < ∑ k,(e k-r) := by
    rw [move_pair (fun l=>l-r) e hij,sum_pair (fun k=>e k-r) hij]
    omega
  exact (orbit_balanced A hp hchain r (move e i j) hsum).trans
    (orbit_transfer A hp hchain e i j (by omega))
termination_by ∑ k,(e k-r)
decreasing_by exact hdec

private theorem elem_perm {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (p : PermN n) (r : ℕ) :
    elem (List.ofFn fun i => A (p i)) r = elem (List.ofFn A) r := by
  rw [←selector_coeff,←selector_coeff]
  congr 1
  simp only [selector,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  exact Equiv.prod_comp p (fun i => 1+Polynomial.C (A i)*Polynomial.X)

private theorem sym_const {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (r : ℕ) :
    orbitSum A (fun _ => r) = (Fintype.card (PermN n):Poly σ)*(∏ i,A i)^r := by
  have H (p : PermN n) : orbitTerm A (fun _ => r) p = (∏ i,A i)^r := by
    unfold orbitTerm
    rw [Finset.prod_pow,Equiv.prod_comp p A]
  simp only [orbitSum,H,sum_const,card_univ,nsmul_eq_mul]

private theorem orbit_rectangles {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (r : ℕ) :
    (∑ t∈(univ : Finset (Fin n)).powersetCard r, orbitSum A (fun i=>if i∈t then n else 0)) =
      (Fintype.card (PermN n):Poly σ) * elem (List.ofFn fun i=>A i^n) r := by
  classical
  unfold orbitSum
  rw [sum_comm]
  have H (p : PermN n) :
      (∑ t∈(univ : Finset (Fin n)).powersetCard r,
        orbitTerm A (fun i => if i∈t then n else 0) p) =
      elem (List.ofFn fun i=>A i^n) r := by
    rw [←elem_perm (fun i=>A i^n) p,elem_ofFn]
    apply sum_congr rfl
    intro t _
    unfold orbitTerm
    calc
      _ = ∏ i, if i∈t then A (p i)^n else 1 := by
        apply prod_congr rfl; intro i _; split <;> simp_all
      _ = _ := by rw [←prod_filter]; simp
  simp only [H,sum_const,card_univ,nsmul_eq_mul]

/-- Rectangular Muirhead inequality for arbitrary coefficientwise ordered
nonnegative polynomial inputs, in the exact normalization required by H1. -/
theorem rectangular {n r : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤j → Below (A i) (A j)) (hr : r≤n) :
    Below ((∏ i,A i)^r)
      (C (1/(n.choose r:ℚ)) * ∑ t∈(univ : Finset (Fin n)).powersetCard r, ∏ i∈t,A i^n) := by
  classical
  let S := (univ : Finset (Fin n)).powersetCard r
  have H (t : Finset (Fin n)) (ht : t∈S) :
      Below (orbitSum A (fun _=>r)) (orbitSum A (fun i=>if i∈t then n else 0)) := by
    apply orbit_balanced A hp hchain
    rw [←sum_filter]
    simp [(mem_powersetCard.mp ht).2,Nat.mul_comm]
  have Htot (m) := sum_le_sum (fun t (ht : t∈S) => H t ht m)
  have Hpoly : Below (∑ _t∈S,orbitSum A (fun _=>r))
      (∑ t∈S,orbitSum A (fun i=>if i∈t then n else 0)) := by
    intro m; simpa only [coeff_sum] using Htot m
  rw [show S=(univ : Finset (Fin n)).powersetCard r from rfl,orbit_rectangles,sym_const,
    sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul] at Hpoly
  intro m
  have h := Hpoly m
  simp only [←MvPolynomial.C_eq_coe_nat,coeff_C_mul] at h
  rw [coeff_C_mul,←elem_ofFn]
  have hcard : (0:ℚ) < Fintype.card (PermN n) := by exact_mod_cast Fintype.card_pos
  have hchoose : (0:ℚ) < n.choose r := by exact_mod_cast Nat.choose_pos hr
  rw [one_div,←div_eq_inv_mul,le_div_iff₀ hchoose]
  apply le_of_mul_le_mul_right (a:= (Fintype.card (PermN n):ℚ)) _ hcard
  linarith only [h]

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MvPolynomial

/-- Coefficientwise rectangular rounding on the cumulative variables of the
original problem. Its type is definitionally the R1.H1 premise. -/
theorem h1_original (n r : ℕ) (_ : 4≤n) (hr : r<n) :
    let x : Fin n → Poly (Fin n) := fun k => ∑ i ∈ univ.filter (fun i => i≤k),X i
    ∀ m, ((∏ i,x i)^r).coeff m ≤
      (C (1/(n.choose r:ℚ))* ∑ t ∈ univ.powersetCard r, ∏ i∈t,(x i)^n).coeff m := by
  let x : Fin n → Poly (Fin n) := fun k => ∑ i ∈ univ.filter (fun i => i≤k),X i
  have hp (i) : Positive (x i) := Positive.sum _ _ fun k _ => Positive.var k
  have hchain (i j : Fin n) (hij : i≤j) : Below (x i) (x j) := by
    intro m
    simp only [x,coeff_sum]
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans hij⟩
    · exact fun k _ _ => Positive.var k m
  exact rectangular x hp hchain hr.le

/-- Complete H2 reduction to arithmetical q=0 grid certificates and
three/four-variable finite endpoints. The target matches the R1.H2 premise. -/
theorem h2_original (four : EndpointFour)
    (small : ∀ n, 5≤n → n<40 → ZeroCertificates n 2)
    (ends : ∀ n, 4≤n → n<40 → Endpoint n)
    (large : ∀ n, 40≤n → ZeroCertificates n 0)
    (n : ℕ) (hn : 4≤n) (A : Fin n → Poly (Fin n))
    (hpos : ∀ i m, 0 ≤ (A i).coeff m) (hchain : ∀ i j, i≤j → ∀ m, (A i).coeff m ≤ (A j).coeff m) :
    let rounded := fun S : Finset (Fin n) =>
      let U : Finset (Fin n) := if S=univ then ∅ else S
      let b := 2*(n-1-U.card)
      (∏ i∈U,A i)^2 * (∏ i,A i)^(b/n) * (C (1/(n.choose (b%n):ℚ)) *
        ∑ T∈univ.powersetCard (b%n),∏ i∈T,A i)
    ∀ m, (C ((1/2:ℚ)^n)* ∑ S, rounded S).coeff m ≤ ((C (1/(n:ℚ))*∑ i,A i)^(2*n-2)).coeff m :=
  h2_from_certificates (fun A hp hc => endpointFour_apply four A hp hc) small ends large n hn A hpos hchain

end MO121687.Full

end

section

/- Imported R1 proofs are from the existing @UlteriorAI reduction, commit
047ae02. The type below is copied from the registered MO 121687 statement. -/

/-!
# Rounding the product exponents in Delanoy's coefficient conjecture

Choose the first summand in the factors indexed by a proper subset S. The resulting monomial
has a common exponent b = 2(n - 1 - |S|) and an extra 2n at each index of S.
Choosing every first summand gives the same monomial as choosing none.

Write b = nq + r. H1 is the rectangular Muirhead comparison that bounds the common
remainder by the average over r-subsets. The rounded product then has degree 2n - 2 in
the ordered inputs A_i = x_i^n. H2 compares this smaller polynomial with the ordinary
power of their arithmetic mean. In dimension three the rounded right side at A = (0, 1, 1)
is 5/24, exceeding the left side 16/81. The proof therefore expands the original polynomial
directly in that dimension.

Ewan Delanoy posed the original question at https://mathoverflow.net/questions/121687.
The desk note by @MMexicann describes the two possible exponent levels of a product term.
H1 uses the exponent comparison from R. F. Muirhead's symmetric-mean inequality.
See https://doi.org/10.1017/S001309150003460X.
-/

namespace OMA.R_mo_121687_R1
open MvPolynomial
open scoped BigOperators

/-- Round the equal exponents r to n on a uniformly chosen r-subset. -/
def H1 : Prop :=
  ∀ (n r : ℕ), 4 ≤ n → r < n →
    let x : Fin n → MvPolynomial (Fin n) ℚ :=
      fun k => ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), X i
    ∀ m, ((∏ i, x i)^r).coeff m ≤
      (C (1 / (n.choose r : ℚ)) *
        ∑ T ∈ Finset.univ.powersetCard r, ∏ i ∈ T, (x i)^n).coeff m

/-- The degree-(2n-2) coefficient comparison on a coefficientwise increasing chain. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ A : Fin n → MvPolynomial (Fin n) ℚ,
    (∀ i m, 0 ≤ (A i).coeff m) →
    (∀ i j, i ≤ j → ∀ m, (A i).coeff m ≤ (A j).coeff m) →
    let rounded := fun S : Finset (Fin n) =>
      let U : Finset (Fin n) := if S = Finset.univ then ∅ else S
      let b := 2 * (n - 1 - U.card)
      (∏ i ∈ U, A i)^2 * (∏ i, A i)^(b/n) *
        (C (1 / (n.choose (b%n) : ℚ)) *
          ∑ T ∈ Finset.univ.powersetCard (b%n), ∏ i ∈ T, A i)
    ∀ m, (C ((1/2 : ℚ)^n) * ∑ S, rounded S).coeff m ≤
      ((C (1/(n : ℚ)) * ∑ i, A i)^(2*n-2)).coeff m

section CoefficientCalculations

private theorem component {R : Type*} [CommMonoid R] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → R) (S : Finset (Fin n)) :
    let U : Finset (Fin n) := if S = Finset.univ then ∅ else S
    (∏ i ∈ S, x i^(2*n-2)) * (∏ i ∈ Sᶜ, (∏ j ∈ Finset.univ.erase i, x j)^2) =
      (∏ i ∈ U, x i^n)^2 * (∏ i, x i)^(2*(n-1-U.card)) := by
  classical
  dsimp only
  by_cases hall : S = Finset.univ
  · subst S
    simp only [Finset.compl_univ, Finset.prod_empty, mul_one, if_true, Finset.card_empty,
      tsub_zero, one_pow, one_mul, Finset.prod_pow]
    congr 1
    omega
  rw [if_neg hall]
  have hs : S.card < n := by
    simpa using Finset.card_lt_card (ssubset_of_subset_of_ne (Finset.subset_univ _) hall)
  have hex (i : Fin n) :
      (∏ j ∈ Finset.univ.erase i, x j)^2 = ∏ j, if j ≠ i then x j^2 else 1 := by
    rw [← Finset.prod_pow, ← Finset.prod_filter]
    congr 1
    ext j
    simp
  simp_rw [hex]
  rw [Finset.prod_comm (s := Sᶜ)]
  have inner (j : Fin n) :
      (∏ i ∈ Sᶜ, if j ≠ i then x j^2 else 1) = x j ^ (2 * (Sᶜ.erase j).card) := by
    rw [← Finset.prod_filter, Finset.prod_const, ← pow_mul]
    have hf : Sᶜ.filter (fun i => j ≠ i) = Sᶜ.erase j := by
      ext i
      simp [ne_comm, and_comm]
    rw [hf]
  simp_rw [inner]
  have prod_on (T : Finset (Fin n)) (f : Fin n → R) :
      (∏ j ∈ T, f j) = ∏ j, if j ∈ T then f j else 1 := by
    rw [← Finset.prod_filter]; simp
  rw [prod_on S (fun i => x i ^ (2*n-2)), prod_on S (fun i => x i^n),
    ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · have hc : i ∉ Sᶜ := by simpa
    simp only [hi, if_true, Finset.erase_eq_of_notMem hc, Finset.card_compl, Fintype.card_fin,
      ← pow_mul, ← pow_add]
    congr 1
    omega
  · have hc : i ∈ Sᶜ := by simpa
    simp only [hi, if_false, one_pow, one_mul, Finset.card_erase_of_mem hc, Finset.card_compl,
      Fintype.card_fin]
    congr 1
    omega

private theorem with_coeff_order {σ : Type*} {target : Prop}
    (work : ∀ [PartialOrder (MvPolynomial σ ℚ)] [IsOrderedRing (MvPolynomial σ ℚ)],
      (∀ p q : MvPolynomial σ ℚ, p ≤ q ↔ ∀ d, p.coeff d ≤ q.coeff d) → target) : target := by
  classical
  let _ : PartialOrder (MvPolynomial σ ℚ) :=
    PartialOrder.lift (fun p d => p.coeff d) (fun _ _ h => MvPolynomial.ext _ _ (congrFun h))
  have hmul {a b c : MvPolynomial σ ℚ} (ha : 0 ≤ a) (h : b ≤ c) : a*b ≤ a*c := by
    intro d
    simp only [coeff_mul]
    apply Finset.sum_le_sum
    intro e _
    refine mul_le_mul_of_nonneg_left (h e.2) ?_
    simpa only [coeff_zero] using ha e.1
  let _ : IsOrderedRing (MvPolynomial σ ℚ) := {
    add_le_add_left := fun a b h c => by
      intro d
      simpa only [coeff_add] using add_le_add_left (h d) (c.coeff d)
    zero_le_one := by intro d; simp only [coeff_zero, coeff_one]; split <;> norm_num
    mul_le_mul_of_nonneg_left := fun {_} h {_ _} hab => hmul h hab
    mul_le_mul_of_nonneg_right := fun {c} h {a b} hab => by simpa only [mul_comm c] using hmul h hab }
  exact work (fun _ _ => Iff.rfl)

set_option maxHeartbeats 4000000 in
private theorem three_numerator {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (a b c : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8*(a^3 + (a+b)^3 + (a+b+c)^3)^4 -
      81*((a^4 + ((a+b)*(a+b+c))^2) * ((a+b)^4 + (a*(a+b+c))^2) *
        ((a+b+c)^4 + (a*(a+b))^2)) := by
  ring_nf
  repeat' apply add_nonneg
  all_goals repeat' apply mul_nonneg
  all_goals first
    | assumption
    | exact pow_nonneg ha _
    | exact pow_nonneg hb _
    | exact pow_nonneg hc _
    | exact Nat.ofNat_nonneg _

set_option maxHeartbeats 4000000 in
private theorem three_nonneg
    (m : Fin 3 →₀ ℕ) :
    let x : Fin 3 → MvPolynomial (Fin 3) ℚ :=
      fun k => ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), X i
    0 ≤ ((C (1/3 : ℚ) * ∑ i, x i^3)^4 -
      ∏ i, C (1/2 : ℚ) * (x i^4 + (∏ j ∈ Finset.univ.erase i, x j)^2)).coeff m := by
  classical
  apply with_coeff_order (σ := Fin 3)
  intro _ _ cmp
  let P := MvPolynomial (Fin 3) ℚ
  have hX (i : Fin 3) : (0 : P) ≤ X i := by
    apply (cmp _ _).2
    intro d
    simp only [coeff_zero, coeff_X]
    split <;> norm_num
  let a : P := X (0 : Fin 3)
  let b : P := X (1 : Fin 3)
  let c : P := X (2 : Fin 3)
  have ha : 0 ≤ a := hX 0
  have hb : 0 ≤ b := hX 1
  have hc : 0 ≤ c := hX 2
  let L := a^3 + (a+b)^3 + (a+b+c)^3
  let R := (a^4 + ((a+b)*(a+b+c))^2) *
    ((a+b)^4 + (a*(a+b+c))^2) * ((a+b+c)^4 + (a*(a+b))^2)
  have hnum : (0 : P) ≤ 8*L^4 - 81*R := three_numerator a b c ha hb hc
  have hrat : (0 : P) ≤ C (1/648 : ℚ) := by
    apply (cmp _ _).2
    intro d
    simp only [coeff_zero, coeff_C]
    split <;> norm_num
  have hscaled := mul_nonneg hrat hnum
  have hpoly : C (1/648 : ℚ) * (8*L^4 - 81*R) =
      (C (1/3 : ℚ)*L)^4 - C (1/2 : ℚ)^3 * R := by
    have h8 : (8 : P) = C (8 : ℚ) := (map_ofNat MvPolynomial.C 8).symm
    have h81 : (81 : P) = C (81 : ℚ) := (map_ofNat MvPolynomial.C 81).symm
    rw [h8, h81, mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_pow,
      ← map_pow, ← map_pow]
    norm_num
  rw [hpoly] at hscaled
  dsimp only
  have low0 : Finset.univ.filter (fun i : Fin 3 => i ≤ 0) = {0} := by decide
  have low1 : Finset.univ.filter (fun i : Fin 3 => i ≤ 1) = {0,1} := by decide
  have low2 : Finset.univ.filter (fun i : Fin 3 => i ≤ 2) = {0,1,2} := by decide
  have e0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1,2} := by decide
  have e1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0,2} := by decide
  have e2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0,1} := by decide
  have h10 : (0 : Fin 3) ≠ 1 := by decide
  have h20 : (0 : Fin 3) ≠ 2 := by decide
  have h21 : (1 : Fin 3) ≠ 2 := by decide
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, e0, e1, e2, low0, low1, low2,
    Finset.sum_insert, Finset.prod_insert, Finset.sum_singleton, Finset.prod_singleton,
    Finset.mem_insert, Finset.mem_singleton, h10, h20, h21, or_self, not_false_eq_true, ← add_assoc]
  simpa only [coeff_zero] using (cmp _ _).1 hscaled m

end CoefficientCalculations

def RootStatement : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n),
    let x : Fin n → MvPolynomial (Fin n) ℚ :=
      fun k => ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), MvPolynomial.X i
    let g : MvPolynomial (Fin n) ℚ :=
      (MvPolynomial.C (1 / (n : ℚ)) * ∑ k, x k ^ n) ^ (2 * n - 2) -
        ∏ k, MvPolynomial.C (1 / 2 : ℚ) * (x k ^ (2 * n - 2) + (∏ j ∈ Finset.univ.erase k, x j) ^ 2)
    ∀ m, 0 ≤ g.coeff m

theorem main : H1 → H2 → RootStatement := by
  classical
  intro hround hmean n hn
  by_cases hthree : n = 3
  · subst n
    dsimp only
    intro m
    exact three_nonneg m
  have hn4 : 4 ≤ n := by omega
  apply with_coeff_order (σ := Fin n)
  intro _ _ cmp
  let x (k : Fin n) : MvPolynomial (Fin n) ℚ :=
    ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), X i
  let A (k : Fin n) := x k^n
  have hX (i : Fin n) : (0 : MvPolynomial (Fin n) ℚ) ≤ X i := by
    apply (cmp _ _).2
    intro m
    simp only [coeff_zero, coeff_X]
    split <;> norm_num
  have hx (i : Fin n) : 0 ≤ x i := Finset.sum_nonneg fun a _ => hX a
  have hmono : Monotone x := by
    intro i j hij
    dsimp only [x]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hij⟩
    · exact fun a _ _ => hX a
  have ha (i : Fin n) : 0 ≤ A i := pow_nonneg (hx i) _
  have haord : Monotone A := fun i _ hij => pow_le_pow_left₀ (hx i) (hmono hij) _
  let rounded := fun S : Finset (Fin n) =>
    let U : Finset (Fin n) := if S = Finset.univ then ∅ else S
    let b := 2 * (n - 1 - U.card)
    (∏ i ∈ U, A i)^2 * (∏ i, A i)^(b/n) *
      (C (1 / (n.choose (b%n) : ℚ)) *
        ∑ T ∈ Finset.univ.powersetCard (b%n), ∏ i ∈ T, A i)
  have step (S : Finset (Fin n)) :
      (∏ i ∈ S, x i^(2*n-2)) * (∏ i ∈ Sᶜ, (∏ j ∈ Finset.univ.erase i, x j)^2) ≤
        rounded S := by
    rw [component (by omega : 1 ≤ n) x S]
    let U : Finset (Fin n) := if S = Finset.univ then ∅ else S
    let b := 2*(n-1-U.card)
    change (∏ i ∈ U, A i)^2 * (∏ i, x i)^b ≤
      (∏ i ∈ U, A i)^2 * (∏ i, A i)^(b/n) * _
    have hsplit : (∏ i, x i)^b = (∏ i, A i)^(b/n) * (∏ i, x i)^(b%n) := by
      dsimp only [A]
      rw [Finset.prod_pow, ← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [hsplit, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left
    · exact (cmp _ _).2 (hround n (b%n) hn4 (Nat.mod_lt _ (by omega)))
    · exact mul_nonneg (pow_nonneg (Finset.prod_nonneg fun i _ => ha i) _)
        (pow_nonneg (Finset.prod_nonneg fun i _ => ha i) _)
  have havg := hmean n hn4 A (fun i m => by simpa only [coeff_zero] using (cmp _ _).1 (ha i) m)
    (fun i j hij => (cmp _ _).1 (haord hij))
  dsimp only
  intro m
  rw [coeff_sub, sub_nonneg, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← map_pow, Fintype.prod_add]
  refine le_trans ?_ (havg m)
  simp only [coeff_C_mul, coeff_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun S _ => (cmp _ _).1 (step S) m

end OMA.R_mo_121687_R1

namespace MO121687.Full

/-- The registered MO 121687 assertion reduced to the finite endpoints and
the baseline-zero arithmetic. No assumptions about the original polynomial
or the rectangular rounding inequality remain. -/
theorem root_from_certificates (four : EndpointFour)
    (small : ∀ n, 5 ≤ n → n < 40 → ZeroCertificates n 2)
    (ends : ∀ n, 4 ≤ n → n < 40 → Endpoint n)
    (large : ∀ n, 40 ≤ n → ZeroCertificates n 0) :
    OMA.R_mo_121687_R1.RootStatement :=
  OMA.R_mo_121687_R1.main h1_original (h2_original four small ends large)

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MO121687.TopHinge MO121687.TopOrder

private def denseCheck (g d : ℕ) : Bool := decide (
  17*d*(d-1)*g^d + 2*g*g^d*(17+31*(g-1)) ≤
  2*(g*(g-1)^d+d*g^d)*(17+31*(g-1)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem denseTable :
    (List.range 38).all (fun i => (List.range (2*(i+2)-1)).all
      (fun j => denseCheck (i+2) (j+2))) = true := by decide

private theorem denseCheck_true (g d : ℕ) (hg : 2≤g) (hg' : g<40) (hd : 2≤d) (hd' : d≤2*g) :
    denseCheck g d = true := by
  have h := List.all_eq_true.mp denseTable (g-2) (List.mem_range.mpr (by omega))
  have he : g-2+2=g := by omega
  rw [he] at h
  have h' := List.all_eq_true.mp h (d-2) (List.mem_range.mpr (by omega))
  simpa [show d-2+2=d by omega] using h'

/-- The unnormalized slope g p^d - g + d. -/
def denseSlope (g d : ℕ) : ℚ := (g:ℚ)*(misses g)^d-g+d

theorem twice_choose (n : ℕ) (hn : 1≤n) :
    ((n.choose 2:ℚ)*2) = (n:ℚ)*(n-1) := by
  have h := Nat.add_one_mul_choose_eq (n-1) 1
  rw [Nat.sub_add_cancel hn,Nat.choose_one_right] at h
  have hh : (n.choose 2:ℚ)*2=(n:ℚ)*((n-1:ℕ):ℚ) := by exact_mod_cast h.symm
  simpa only [Nat.cast_sub hn,Nat.cast_one] using hh

theorem denseSlope_bound (g d : ℕ) (hg : 2≤g) (hg' : g<40) (hd : 2≤d) (hd' : d≤2*g) :
    (d.choose 2:ℚ)*17 ≤ denseSlope g d*(17+31*((g:ℚ)-1)) := by
  have h := of_decide_eq_true (denseCheck_true g d hg hg' hd hd')
  have hd1 : 1≤d := by omega
  have hg1 : 1≤g := by omega
  have HH : 17*(d:ℚ)*(d-1)*(g:ℚ)^d + 2*g*(g:ℚ)^d*(17+31*(g-1)) ≤
      2*(g*((g:ℚ)-1)^d + d*(g:ℚ)^d)*(17+31*(g-1)) := by
    have HH := (Nat.cast_le (α:=ℚ)).mpr h
    push_cast [Nat.cast_sub hd1,Nat.cast_sub hg1] at HH
    exact HH
  have HG : (0:ℚ)<g := by positivity
  have Hgp : (0:ℚ)<(g:ℚ)^d := pow_pos HG _
  have HM : misses g * (g:ℚ)=g-1 := by unfold misses hit; field_simp
  have hm : (misses g)^d*(g:ℚ)^d=((g:ℚ)-1)^d := by rw [←mul_pow,HM]
  apply le_of_mul_le_mul_right (a:=(g:ℚ)^d) _ Hgp
  unfold denseSlope
  have h₂ := twice_choose d hd1
  linear_combination (norm := ring_nf) HH/2 + (17/2)*(g:ℚ)^d*h₂ -
    (g:ℚ)*(17+31*(g-1))*hm
  exact le_rfl

/-- An increasing scalar factor with nonnegative total signed mass
gives nonnegative mass to every upper set of a linearly ordered grid. -/
theorem upperMass_one_crossing {α : Type*} [LinearOrder α] (s : Finset α) (w f : α → ℚ)
    (hw : ∀ i∈s,0≤w i) (hf : MonotoneOn f (s:Set α)) (htot : 0≤∑i∈s,w i*f i) :
    UpperMass s (fun i=>w i*f i) := by
  classical
  intro t ht hu
  by_cases h : ∃ i∈t,f i<0
  · obtain ⟨i,hi,hneg⟩ := h
    have H : ∑j∈s\t,w j*f j ≤ 0 := by
      apply sum_nonpos
      intro j hj
      obtain ⟨hjs,hjt⟩ := mem_sdiff.mp hj
      have hji : j ≤ i := le_of_not_ge fun hij => hjt (hu hi hjs hij)
      exact mul_nonpos_of_nonneg_of_nonpos (hw _ hjs) ((hf hjs (ht hi) hji).trans hneg.le)
    have hsum := sum_sdiff ht (f:=fun j=>w j*f j)
    linarith
  · push Not at h
    exact sum_nonneg fun i hi => mul_nonneg (hw _ (ht hi)) (h i hi)

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MO121687.TopHinge MO121687.TopOrder

def doubleGain (g u d : ℕ) : ℚ :=
  (1-(u:ℚ)/g)*((2*u).choose d:ℚ) + ((u:ℚ)/g)*((2*u-2).choose d:ℚ)

def doubleGap (g u d : ℕ) : ℚ :=
  ((2*u).choose d:ℚ)*(misses g)^d-doubleGain g u d

private theorem doubleGain_convolution (g u v d : ℕ) :
    TopHinge.gain univ (fourMass g u v) (slots 0) (2*u+v) d =
      ∑ ij ∈ antidiagonal d, doubleGain g u ij.1*singleGain g v ij.2 := by
  have ha (i : Bool) : 2*i.toNat≤2*u ∨ bernMass g u i=0 := by
    cases i <;> by_cases hu : u=0 <;> simp [bernMass,hu] <;> omega
  have hb (i : Bool) : i.toNat ≤ v ∨ bernMass g v i=0 := by
    cases i <;> by_cases hv : v=0 <;> simp [bernMass,hv] <;> omega
  rw [show TopHinge.gain univ (fourMass g u v) (slots 0) (2*u+v) d =
      ∑ ij ∈ antidiagonal d, TopHinge.gain univ (bernMass g u) (fun i => 2*i.toNat) (2*u) ij.1 *
        TopHinge.gain univ (bernMass g v) Bool.toNat v ij.2 from
      gain_independent_layers _ _ _ _ _ _ _ ha hb]
  apply sum_congr rfl
  intro ij hij
  simp [TopHinge.gain,bernMass,doubleGain,singleGain]
  ring

theorem doubleGap_zero_one (g u d : ℕ) (hg : 0<g) (hd : d<2) : doubleGap g u d=0 := by
  by_cases hu : u=0
  · subst u
    interval_cases d <;> simp [doubleGap,doubleGain]
  have hu2 : 2≤2*u := by omega
  interval_cases d
  · unfold doubleGap doubleGain; simp
  · simp only [doubleGap,doubleGain,pow_one,Nat.choose_one_right,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_sub hu2]
    unfold misses hit
    field_simp
    ring

private theorem pascal_twice (m k : ℕ) :
    (m+2).choose (k+2)+m.choose k = m.choose (k+2)+2*(m+1).choose (k+1) := by
  simp only [Nat.choose_succ_succ,Nat.succ_eq_add_one]
  rw [show k+1+1=k+2 by omega]
  omega

theorem doubleGap_factor (g u d : ℕ) (hg : 0<g) (hd : 2≤d) :
    (g:ℚ)*(d.choose 2:ℚ)*doubleGap g u d =
      ((2*u-2).choose (d-2):ℚ)*(u:ℚ)*((2*u-1)*denseSlope g d-(d.choose 2:ℚ)) := by
  by_cases hu : u=0
  · subst u
    have H : Nat.choose 0 d=0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [doubleGap,doubleGain,H]
  have hu2 : 2≤2*u := by omega
  have hpas : ((2*u).choose d:ℚ) + ((2*u-2).choose (d-2):ℚ) =
      ((2*u-2).choose d:ℚ)+2*((2*u-1).choose (d-1):ℚ) := by
    have h := pascal_twice (2*u-2) (d-2)
    rw [show 2*u-2+2=2*u by omega,show d-2+2=d by omega,show 2*u-2+1=2*u-1 by omega,
      show d-2+1=d-1 by omega] at h
    exact_mod_cast h
  have hder : 2*(u:ℚ)*((2*u-1).choose (d-1):ℚ) = ((2*u).choose d:ℚ)*(d:ℚ) := by
    have h := Nat.add_one_mul_choose_eq (2*u-1) (d-1)
    rw [show 2*u-1+1=2*u by omega,show d-1+1=d by omega] at h
    exact_mod_cast h
  have hdelta : (u:ℚ)*(((2*u).choose d:ℚ)-((2*u-2).choose d:ℚ)) =
      (d:ℚ)*((2*u).choose d:ℚ)-u*((2*u-2).choose (d-2):ℚ) := by
    linear_combination (u:ℚ)*hpas+hder
  have hstep : (g:ℚ)*doubleGap g u d = denseSlope g d*((2*u).choose d:ℚ) -
      u*((2*u-2).choose (d-2):ℚ) := by
    calc
      _ = (g:ℚ)*((misses g)^d-1)*((2*u).choose d:ℚ) +
        (u:ℚ)*(((2*u).choose d:ℚ)-((2*u-2).choose d:ℚ)) := by
          unfold doubleGap doubleGain
          field_simp
          ring
      _ = _ := by rw [hdelta]; unfold denseSlope; ring
  have HC : ((2*u).choose d:ℚ)*(d.choose 2:ℚ) = (u:ℚ)*(2*u-1)*((2*u-2).choose (d-2):ℚ) := by
    have h : ((2*u).choose d:ℚ)*(d.choose 2:ℚ) =
      ((2*u).choose 2:ℚ)*((2*u-2).choose (d-2):ℚ) := by exact_mod_cast Nat.choose_mul (n:=2*u) hd
    have htwo := twice_choose (2*u) (by omega)
    push_cast at htwo
    rw [h]
    linear_combination ((2*u-2).choose (d-2):ℚ)*htwo/2
  linear_combination (d.choose 2:ℚ)*hstep+denseSlope g d*HC

/-- Pointwise convolution lifts the one-dimensional double-layer upper-set
comparison to the two independent layers of a complete q=0 component. -/
theorem joint_of_double {k g s b : ℕ} (hg : 2≤g)
    (hdbl : ∀ d, UpperMass (layerSupport k g s) (fun u=>layerWeight k g s u*doubleGap g u d)) :
    ComponentCertificate k g 0 s b := by
  intro d _ t ht hupper
  let U := layerSupport k g s
  let V := layerSupport k g b
  let W := layerWeight k g s
  let Z := layerWeight k g b
  let p := misses g
  have hW (u) : 0≤W u := by dsimp [W,layerWeight]; positivity
  have hZ (v) : 0≤Z v := by dsimp [Z,layerWeight]; positivity
  have hp := misses_nonneg g (by omega)
  have hg' : (0:ℚ)<g := by positivity
  have hOne (e) : UpperMass V (fun v=>Z v*((v.choose e:ℚ)*p^e)-Z v*singleGain g v e) := by
    intro T hT _
    exact sum_nonneg fun v _ => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (singleGain_le g v e (by omega)) (hZ _))
  have hD (e) : UpperMass U (fun u=>W u*(((2*u).choose e:ℚ)*p^e)-W u*doubleGain g u e) := by
    simpa only [doubleGap,mul_sub] using hdbl e
  let A (ij : ℕ × ℕ) (z : ℕ × ℕ) :=
    (W z.1*(((2*z.1).choose ij.1:ℚ)*p^ij.1))*(Z z.2*((z.2.choose ij.2:ℚ)*p^ij.2)) -
    (W z.1*doubleGain g z.1 ij.1)*(Z z.2*singleGain g z.2 ij.2)
  have hA (ij : ℕ × ℕ) : UpperMass (grid k g s b) (A ij) := by
    apply upperMass_product (hD _) (hOne _)
    · intro u hu
      have hgu : u≤g := (Finset.mem_filter.mp hu).2.1
      have huq : (u:ℚ)≤g := by exact_mod_cast hgu
      have h : 0≤1-(u:ℚ)/g := sub_nonneg.mpr ((div_le_one hg').mpr huq)
      apply mul_nonneg (hW u)
      unfold doubleGain
      positivity
    · intro v _
      exact mul_nonneg (hZ v) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
  have he (z : ℕ × ℕ) : gridWeight k g s b z * localGap g (totalSlots 0 g z.1 z.2) d 0 z.1 z.2 =
      ∑ ij∈antidiagonal d,A ij z := by
    rw [localGap,show totalSlots 0 g z.1 z.2=2*z.1+z.2 by simp [totalSlots],
      doubleGain_convolution,Nat.add_choose_eq,Nat.cast_sum,sum_mul,mul_sub,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro ij hij
    have h := mem_antidiagonal.mp hij
    rw [←h,pow_add,Nat.cast_mul]
    dsimp [A,W,Z,p,gridWeight]
    ring
  simp_rw [he]
  rw [sum_comm]
  exact sum_nonneg fun ij _ => hA ij t ht hupper

end MO121687.Full

end

section


namespace MO121687.Full
open Finset MO121687.TopHinge MO121687.TopOrder

/-- First and second factorial moments of the unnormalized doubled-subset law. -/
def denseMoment (k g s : ℕ) : Prop :=
  let S := layerSupport k g s
  let W := layerWeight k g s
  (∑ u∈S,W u*u*((u:ℚ)-1))*((k:ℚ)+g-1) =
    (∑ u∈S,W u*u)*((g:ℚ)-1)*((s:ℚ)-1)

/-- The sharp dense threshold gives the one-dimensional double-layer
certificate for every k,s and each of the finitely many small top sizes. -/
theorem dense_double_upper (k g s d : ℕ) (hg : 2≤g) (hsmall : g<40)
    (hs : 1≤s) (hdensity : 31*(k+g-1)≤34*(s-1)) (hmoment : denseMoment k g s) :
    UpperMass (layerSupport k g s) (fun u=>layerWeight k g s u*doubleGap g u d) := by
  let U := layerSupport k g s
  let W := layerWeight k g s
  have hW (u) : 0≤W u := by dsimp [W,layerWeight]; positivity
  by_cases hd : d<2
  · intro t ht hu
    simp [doubleGap_zero_one g _ d (by omega) hd]
  by_cases high : 2*g<d
  · intro t ht _
    apply sum_nonneg
    intro u hu
    have hug : u≤g := (mem_filter.mp (ht hu)).2.1
    have h0 : (2*u).choose d=0 := Nat.choose_eq_zero_of_lt (by omega)
    have h1 : (2*u-2).choose d=0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [doubleGap,doubleGain,h0,h1]
  let a := denseSlope g d
  let c : ℚ := d.choose 2
  let G : ℚ := (g:ℚ)-1
  let N : ℚ := (k:ℚ)+g-1
  let K : ℚ := (s:ℚ)-1
  let P := ∑ u∈U, W u*u
  let Q := ∑ u∈U, W u*u*((u:ℚ)-1)
  have hP : 0≤P := sum_nonneg fun u _ => mul_nonneg (hW u) (Nat.cast_nonneg u)
  have hG : 0≤G := by dsimp [G]; exact_mod_cast (show (0:ℤ)≤g-1 by omega)
  have hN : 0<N := by dsimp [N]; exact_mod_cast (show (0:ℤ)< k+g-1 by omega)
  have hC : 0<c := by dsimp [c]; exact_mod_cast Nat.choose_pos (show 2≤d by omega)
  have hF := denseSlope_bound g d hg hsmall (by omega) (by omega)
  change c*17 ≤ a*(17+31*G) at hF
  have ha : 0≤a := nonneg_of_mul_nonneg_left ((by positivity : 0≤c*17).trans hF)
    (by positivity : 0<17+31*G)
  have hR : 31*N≤34*K := by
    have h := (Nat.cast_le (α:=ℚ)).mpr hdensity
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show 1≤k+g by omega),
      Nat.cast_sub hs,Nat.cast_add,Nat.cast_one,N,K] using h
  have hm : Q*N=P*G*K := hmoment
  have hQ : 31*P*G ≤ 34*Q := by
    apply le_of_mul_le_mul_right (a:=N) _ hN
    have h := mul_le_mul_of_nonneg_right hR (mul_nonneg hP hG)
    linear_combination h - 34*hm
  have hmass : 0≤∑ u∈U,(W u*(u:ℚ))*((2*u-1)*a-c) := by
    have htotal : (∑ u∈U,(W u*(u:ℚ))*((2*u-1)*a-c)) = (P+2*Q)*a-P*c := by
      dsimp [P,Q]
      simp only [add_mul,sub_mul,sum_mul,mul_sum,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl
      intro u _
      ring
    rw [htotal]
    have h1 := mul_le_mul_of_nonneg_left hF hP
    have h2 := mul_le_mul_of_nonneg_right hQ ha
    linarith only [h1,h2]
  let B (u : ℕ) := (W u*(u:ℚ))*((2*u-1)*a-c)
  have HB : UpperMass U B := by
    apply upperMass_one_crossing U (fun u=>W u*u) (fun u=>(2*u-1)*a-c)
    · intro u _; exact mul_nonneg (hW u) (Nat.cast_nonneg _)
    · intro u _ v _ huv
      have h : (u:ℚ)≤v := by exact_mod_cast huv
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith) ha) _
    · exact hmass
  let F (u : ℕ) : ℚ := ((2*u-2).choose (d-2):ℚ)/((g:ℚ)*c)
  have hgc : (0:ℚ)<g*c := by positivity
  have H := upperMass_mul (r:=F) HB (fun u _ => by dsimp [F]; positivity)
    (by
      intro u _ v _ huv
      apply (div_le_div_iff_of_pos_right hgc).mpr
      exact_mod_cast Nat.choose_le_choose (d-2) (show 2*u-2≤2*v-2 by omega))
  intro t ht hu
  refine (H t ht hu).trans_eq (sum_congr rfl ?_)
  intro u _
  have hf := doubleGap_factor g u d (by omega) (by omega)
  change (g:ℚ)*c*doubleGap g u d = _ at hf
  change F u*B u=W u*doubleGap g u d
  calc
    _ = W u*(((2*u-2).choose (d-2):ℚ)*(u:ℚ)*((2*u-1)*a-c))/((g:ℚ)*c) := by
      dsimp [F,B]; ring
    _ = W u*((g:ℚ)*c*doubleGap g u d)/((g:ℚ)*c) := by rw [hf]
    _ = _ := by field_simp

theorem dense_component_cert (k g s b : ℕ) (hg : 2≤g) (hsmall : g<40)
    (hs : 1≤s) (hdensity : 31*(k+g-1)≤34*(s-1)) (hmoment : denseMoment k g s) :
    ComponentCertificate k g 0 s b :=
  joint_of_double hg (dense_double_upper k g s · hg hsmall hs hdensity hmoment)

end MO121687.Full

end

section


namespace MO121687.Full
open Finset

private theorem range_vandermonde (k g s : ℕ) :
    (∑ i ∈ range (s+1), (g.choose i:ℚ)*(k.choose (s-i):ℚ)) = ((k+g).choose s:ℚ) := by
  have H := Nat.add_choose_eq g k s
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g.choose i*k.choose j)] at H
  rw [Nat.add_comm] at H
  exact_mod_cast H.symm

/-- Every factorial moment of the unnormalized top-group hypergeometric law. -/
theorem layerWeight_moment (k g s j : ℕ) (hj : j≤s) (hg : j≤g) :
    (∑ i ∈ layerSupport k g s, layerWeight k g s i*(i.choose j:ℚ)) =
      (g.choose j:ℚ)*((k+g-j).choose (s-j):ℚ) := by
  have hsub : layerSupport k g s ⊆ range (s+1) := filter_subset _ _
  rw [sum_subset hsub]
  swap
  · intro i hi hn
    have h : g < i ∨ k < s-i := by
      by_contra! hc
      exact hn (mem_filter.mpr ⟨hi,hc.1,hc.2⟩)
    rcases h with h | h <;> simp [layerWeight,Nat.choose_eq_zero_of_lt h]
  let l := s-j
  have hct : s+1=j+(l+1) := by dsimp [l]; omega
  rw [hct, sum_range_add]
  have hz : (∑ i ∈ range j, layerWeight k g s i*(i.choose j:ℚ)) = 0 :=
    sum_eq_zero (fun i hi => by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)])
  rw [hz,zero_add]
  have hterm (i : ℕ) : layerWeight k g s (j+i)*((j+i).choose j:ℚ) =
      (g.choose j:ℚ)*(((g-j).choose i:ℚ)*(k.choose (l-i):ℚ)) := by
    have H := Nat.choose_mul (n:=g) (k:=j+i) (s:=j) (by omega)
    rw [show j+i-j=i by omega] at H
    have H' : (g.choose (j+i):ℚ)*((j+i).choose j:ℚ) =
      (g.choose j:ℚ)*((g-j).choose i:ℚ) := by exact_mod_cast H
    unfold layerWeight
    rw [show s-(j+i)=l-i by dsimp [l]; omega]
    linear_combination (k.choose (l-i):ℚ)*H'
  simp_rw [hterm]
  rw [←mul_sum, range_vandermonde, show k+(g-j)=k+g-j by omega]

def layerProb (k g s i : ℕ) : ℚ := layerWeight k g s i/((k+g).choose s:ℚ)

theorem layerProb_nonneg (k g s i : ℕ) : 0≤layerProb k g s i := by
  unfold layerProb layerWeight
  positivity

theorem layerProb_mass (k g s : ℕ) (hs : s≤k+g) :
    ∑ i ∈ layerSupport k g s, layerProb k g s i = 1 := by
  have H := layerWeight_moment k g s 0 (by omega) (by omega)
  simp at H
  unfold layerProb
  simp_rw [div_eq_mul_inv]
  rw [←sum_mul,H,mul_inv_cancel₀ (by exact_mod_cast (Nat.choose_pos hs).ne')]

theorem layerProb_mean (k g s : ℕ) (hg : 0<g) (hs : s≤k+g) :
    (∑ i ∈ layerSupport k g s, layerProb k g s i*((i:ℚ)/g)) = (s:ℚ)/(k+g) := by
  by_cases h0 : s=0
  · subst s
    rw [Nat.cast_zero,zero_div]
    apply sum_eq_zero
    intro i hi
    have hh := mem_range_succ_iff.mp (mem_filter.mp hi).1
    have hz : i=0 := by omega
    simp [hz]
  have H := layerWeight_moment k g s 1 (by omega) hg
  simp only [Nat.choose_one_right] at H
  have hchoose : ((k+g:ℕ):ℚ)*((k+g-1).choose (s-1):ℚ) = ((k+g).choose s:ℚ)*s := by
    have hr := Nat.add_one_mul_choose_eq (k+g-1) (s-1)
    rw [Nat.sub_add_cancel (show 1≤k+g by omega),Nat.sub_add_cancel (show 1≤s by omega)] at hr
    exact_mod_cast hr
  have hd : ((k+g).choose s:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hs).ne'
  calc
    _ = (∑ i ∈ layerSupport k g s, layerWeight k g s i*(i:ℚ)) / (((k+g).choose s:ℚ)*g) := by
      rw [div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun i _ => by unfold layerProb; simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ = _ := by
      rw [H]
      push_cast at hchoose
      field_simp
      linear_combination hchoose

end MO121687.Full

end

section


namespace MO121687.Full
open Finset

theorem layer_denseMoment (k g s : ℕ) (hg : 2≤g) (hs : 2≤s) : denseMoment k g s := by
  let n := k+g
  let W := layerWeight k g s
  let U := layerSupport k g s
  let H := (n-1).choose (s-1)
  let K := (n-2).choose (s-2)
  have h1 : (∑u∈U,W u*(u:ℚ)) = (g:ℚ)*H := by
    simpa only [Nat.choose_one_right] using (layerWeight_moment k g s 1 (by omega) (by omega))
  have h2 := layerWeight_moment k g s 2 hs hg
  have hQ : (∑u∈U,W u*(u:ℚ)*((u:ℚ)-1)) = (g:ℚ)*(g-1)*K := by
    have hterm (u : ℕ) : W u*(u:ℚ)*((u:ℚ)-1) = (W u*(u.choose 2:ℚ))*2 := by
      cases u with
      | zero => simp
      | succ u => linear_combination -(W (u+1))*twice_choose (u+1) (by omega)
    simp_rw [hterm]
    change (∑ u∈layerSupport k g s,layerWeight k g s u*(u.choose 2:ℚ)*2) = _
    rw [←sum_mul,h2]
    linear_combination (K:ℚ)*twice_choose g (by omega)
  have hrat : ((n:ℚ)-1)*(K:ℚ) = (H:ℚ)*((s:ℚ)-1) := by
    have h := Nat.add_one_mul_choose_eq (n-2) (s-2)
    have hn : 2≤n := by dsimp [n]; omega
    rw [show n-2+1=n-1 by omega, show s-2+1=s-1 by omega] at h
    have hz : ((n-1:ℕ):ℚ)*(K:ℚ) = (H:ℚ)*((s-1:ℕ):ℚ) := by exact_mod_cast h
    simpa only [Nat.cast_sub (show 1≤n by omega),Nat.cast_sub (show 1≤s by omega),
      Nat.cast_one] using hz
  change (∑u∈U,W u*(u:ℚ)*((u:ℚ)-1))*((k:ℚ)+g-1) =
    (∑u∈U,W u*(u:ℚ))*((g:ℚ)-1)*((s:ℚ)-1)
  rw [hQ,h1]
  have hN : (n:ℚ) = (k:ℚ)+g := by simp [n]
  rw [←hN]
  linear_combination (g:ℚ)*((g:ℚ)-1)*hrat

theorem dense_zero_certificate {k g s b : ℕ} (hg : 2≤g) (hsmall : g<40)
    (hdensity : 31*(k+g-1) ≤ 34*(s-1)) : ComponentCertificate k g 0 s b := by
  have hs : 2≤s := by omega
  exact dense_component_cert k g s b hg hsmall (by omega) hdensity (layer_denseMoment k g s hg hs)

end MO121687.Full

end

section


namespace MO121687.TopHinge

open Finset

/-- The expected loss above level two in L iid Bernoulli trials. -/
def binCall (g L : ℕ) : ℚ :=
  2*misses g^L + (L:ℚ)*hit g*misses g^(L-1) - 2 + (L:ℚ)*hit g

/-- Its forward slope at L. -/
def binSlope (g L : ℕ) : ℚ :=
  hit g * (1-misses g^L - (L:ℚ)*hit g*misses g^(L-1))

theorem putGap_two_eq_call (g u v : ℕ) :
    putGap g (2*u+v) 0 u v 2 = binCall g (2*u+v) - ((u:ℚ)/g)*((v:ℚ)/g) := by
  rw [putGap_two]
  unfold binCall hit
  push_cast
  ring

theorem binCall_succ (g L : ℕ) :
    binCall g (L+1) = binCall g L + binSlope g L := by
  cases L with
  | zero => simp [binCall,binSlope,misses]; ring
  | succ L =>
    simp only [binCall,binSlope,Nat.cast_add,Nat.cast_one,
      Nat.add_sub_cancel, pow_succ, misses]
    ring

theorem binSlope_mono (g : ℕ) (hg : 0<g) : Monotone (binSlope g) := by
  apply monotone_nat_of_le_succ
  intro L
  cases L with
  | zero => simp [binSlope,misses]
  | succ L =>
    have hpos : 0 ≤ ((L:ℚ)+1)*(hit g)^3*(misses g)^L := by
      have h := misses_nonneg _ hg
      have hu : 0 ≤ hit g := by unfold hit; positivity
      positivity
    apply sub_nonneg.mp
    calc
      (0:ℚ) ≤ _ := hpos
      _ = _ := by
        simp only [binSlope,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ,misses]
        ring

private theorem seq_tangent (F S : ℕ → ℚ) (hF : ∀ k, F (k+1)=F k+S k)
    (hS : Monotone S) (m k : ℕ) :
    F m + ((k:ℚ)-m)*S m ≤ F k := by
  have hpair (j l : ℕ) :
      F j + (l:ℚ)*S j ≤ F (j+l) ∧ F (j+l) ≤ F j + (l:ℚ)*S (j+l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [←Nat.add_assoc, hF]
      push_cast
      constructor
      · linarith only [ih.1, hS (show j ≤ j+l by omega)]
      · have htop := hS (show j+l ≤ j+l+1 by omega)
        have hl := mul_le_mul_of_nonneg_left htop (show 0≤(l:ℚ) by positivity)
        linarith only [ih.2, htop, hl]
  by_cases hm : m≤k
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
    simpa using (hpair m l).1
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show k≤m by omega)
    have H := (hpair k l).2
    push_cast
    linarith only [H]

def callA (g : ℕ) : ℚ := (misses g)^(2*g)*(2+2/(misses g))

def callB (g : ℕ) : ℚ := 1-(misses g)^(2*g)*(1+2/(misses g))

theorem binCall_tangent (g k : ℕ) (hg : 2≤g) :
    callA g + callB g*((k:ℚ)/g-2) ≤ binCall g k := by
  have HG : (1:ℚ)<g := by exact_mod_cast hg
  have hp : misses g≠0 := ne_of_gt (sub_pos.mpr ((div_lt_one (by positivity)).mpr HG))
  have hmem : (misses g)^(2*g-1) = (misses g)^(2*g)/(misses g) := by
    apply (eq_div_iff hp).mpr
    rw [← pow_succ, show 2*g-1+1=2*g by omega]
  have ha : binCall g (2*g)=callA g := by
    unfold binCall callA
    rw [hmem]
    push_cast
    unfold hit
    field_simp
    ring
  have hb : binSlope g (2*g)=callB g/(g:ℚ) := by
    unfold binSlope callB
    rw [hmem]
    push_cast
    unfold hit
    field_simp
    ring
  have H := seq_tangent (binCall g) (binSlope g) (binCall_succ g) (binSlope_mono g (by omega)) (2*g) k
  rw [ha,hb] at H
  push_cast at H
  convert H using 1
  field_simp


/-- The classical monotonicity follows by a single Bernoulli estimate. -/
theorem misses_self_pow_step (g : ℕ) (hg : 2≤g) :
    (misses g)^g ≤ (misses (g+1))^(g+1) := by
  have HG : (1:ℚ)<g := by exact_mod_cast hg
  have hp : 0<misses g := sub_pos.mpr ((div_lt_one (by positivity)).mpr HG)
  have hp' : 0<misses (g+1) := by
    unfold misses hit
    push_cast
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hgm : (0:ℚ)<g-1 := by linarith
  let x := 1/(((g:ℚ)-1)*(g+1))
  have hx : 0<x := by dsimp [x]; positivity
  have hb := one_add_mul_le_pow (show (-2:ℚ)≤x by linarith) g
  have hratio : misses g*(1+x)=misses (g+1) := by
    unfold misses hit x
    push_cast
    field_simp
    ring
  have hbase : 1 ≤ (1+(g:ℚ)*x)*misses (g+1) := by
    unfold x misses hit
    push_cast
    field_simp
    linarith
  calc
    _ = (misses g)^g*1 := by ring
    _ ≤ (misses g)^g*((1+(g:ℚ)*x)*misses (g+1)) :=
      mul_le_mul_of_nonneg_left hbase (pow_nonneg hp.le _)
    _ ≤ (misses g)^g*((1+x)^g*misses (g+1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hp'.le) (pow_nonneg hp.le _)
    _ = _ := by rw [←mul_assoc,←mul_pow,hratio,pow_succ]

private theorem second_order_bernoulli (x : ℚ) (hx : 0≤x) (n : ℕ) :
    1+(n:ℚ)*x+(n:ℚ)*(n-1)*x^2/2 ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0≤(n:ℚ)*(n-1) := by
      cases n with
      | zero => norm_num
      | succ n =>
        push_cast
        rw [add_sub_cancel_right]
        positivity
    have hC := mul_nonneg hp (pow_nonneg hx 3)
    push_cast
    rw [pow_succ (1+x) n]
    linarith only [mul_le_mul_of_nonneg_right ih (show 0≤1+x by linarith),hC]

theorem misses_self_pow_le (g : ℕ) (hg : 2≤g) : (misses g)^g ≤ 2/5 := by
  have HG : (1:ℚ)<g := by exact_mod_cast hg
  have hp : 0<misses g := sub_pos.mpr ((div_lt_one (by positivity)).mpr HG)
  have hgm : (0:ℚ)<g-1 := by linarith
  let x := 1/((g:ℚ)-1)
  have hx : 0<x := by dsimp [x]; positivity
  have ha := second_order_bernoulli x hx.le g
  have hbase : (5:ℚ)/2 ≤ 1+(g:ℚ)*x+g*(g-1)*x^2/2 := by
    unfold x
    field_simp
    linarith
  have hB := le_trans hbase ha
  have hratio : (1+x)*misses g=1 := by
    unfold x misses hit
    field_simp
    ring
  have H := mul_le_mul_of_nonneg_right hB (pow_nonneg hp.le g)
  rw [← mul_pow, hratio,one_pow] at H
  linarith

theorem call_bounds (g : ℕ) (hg : 40≤g) :
    13/25 ≤ callA g ∧ 1/2 ≤ callB g ∧ callB g ≤ 61/100 := by
  have HG : (40:ℚ)≤g := by exact_mod_cast hg
  have hp : 0<misses g := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hlow (k : ℕ) : 40≤k → (misses 40)^40≤(misses k)^k := by
    intro hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (misses_self_pow_step n (by omega))
  have hpow : (13:ℚ)/100 ≤ (misses g)^(2*g) := by
    rw [Nat.mul_comm, pow_mul]
    have h := pow_le_pow_left₀ (pow_nonneg (misses_nonneg 40 (by decide)) 40) (hlow g hg) 2
    exact le_trans (by norm_num [misses,hit] : (13:ℚ)/100 ≤ ((misses 40)^40)^2) h
  have hpow' : (misses g)^(2*g) ≤ (4:ℚ)/25 := by
    rw [Nat.mul_comm,pow_mul]
    exact le_trans (pow_le_pow_left₀ (pow_nonneg hp.le g) (misses_self_pow_le g (by omega)) 2)
      (by norm_num)
  have hrat : (2:ℚ) ≤ 2/(misses g) := by
    apply (le_div_iff₀ hp).mpr
    unfold misses hit
    have : (0:ℚ)≤1/g := by positivity
    linarith
  have hrat' : 2/(misses g) ≤ (80:ℚ)/39 := by
    apply (div_le_iff₀ hp).mpr
    unfold misses hit
    field_simp
    linarith
  unfold callA callB
  constructor
  · linarith only [mul_le_mul hpow (show 4≤2+2/misses g by linarith)
        (by norm_num : (0:ℚ)≤4) (pow_nonneg hp.le (2*g))]
  · constructor
    · linarith only [mul_le_mul hpow' (show 1+2/misses g≤1+(80:ℚ)/39 by linarith)
          (by linarith : 0≤1+2/misses g) (by norm_num : (0:ℚ)≤4/25)]
    · linarith only [mul_le_mul hpow (show 3≤1+2/misses g by linarith)
          (by norm_num : (0:ℚ)≤3) (pow_nonneg hp.le (2*g))]


/-- Weighted covariance on any finite subset of a chain. -/
theorem centered_mono_nonneg {α : Type*} [LinearOrder α] (I : Finset α)
    (w f x : α → ℚ) (t : ℚ) (hw : ∀ i ∈ I, 0≤w i)
    (h1 : ∑ i ∈ I, w i = 1) (ht : ∑ i ∈ I, w i*x i=t)
    (hf : MonotoneOn f (I : Set α)) (hx : MonotoneOn x (I : Set α)) :
    0 ≤ ∑ i ∈ I, w i*f i*(x i-t) := by
  classical
  have hzero : ∑ i ∈ I, w i*(x i-t)=0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,←sum_mul,h1,ht]
    ring
  have sep (a b : α → ℚ) :
      (∑ i ∈ I, ∑ j ∈ I, (w i*a i)*(w j*b j)) =
        (∑ i ∈ I, w i*a i)*(∑ j ∈ I, w j*b j) := by
    rw [sum_mul]
    exact sum_congr rfl fun i _ => (mul_sum ..).symm
  have hpair (i j : α) (hi : i∈I) (hj : j∈I) :
      0≤(w i*w j)*((f i-f j)*(x i-x j)) := by
    apply mul_nonneg (mul_nonneg (hw i hi) (hw j hj))
    rcases le_total i j with hij | hji
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hi hj hij))
        (sub_nonpos.mpr (hx hi hj hij))
    · exact mul_nonneg (sub_nonneg.mpr (hf hj hi hji)) (sub_nonneg.mpr (hx hj hi hji))
  have H := sum_nonneg (fun i hi => sum_nonneg (fun j hj => hpair i j hi hj))
  have expand (i j : α) : (w i*w j)*((f i-f j)*(x i-x j)) =
      (w i*(f i*(x i-t)))*(w j*1) - (w i*f i)*(w j*(x j-t)) -
      (w i*(x i-t))*(w j*f j) + (w i*1)*(w j*(f j*(x j-t))) := by ring
  simp_rw [expand,sum_add_distrib,sum_sub_distrib] at H
  rw [sep _ (fun _ => 1),sep _ (fun j => x j-t),sep (fun i => x i-t),
    sep (fun _ => 1)] at H
  simp only [mul_one,hzero,h1,one_mul,mul_zero,zero_mul,sub_zero,←mul_assoc] at H
  linarith only [H]

private theorem strike_two_scalar (A B t z yn : ℚ)
    (hA : 13/25≤A) (hB : 1/2≤B) (hB' : B≤61/100)
    (hy : 0≤yn) (hy' : yn≤1/40) (hz : z=2-2*t-2*yn) :
    (t≤B → 0≤A-2*B+2*B*t+(B-t)*z) ∧
      (B≤t → 0≤A-2*B+2*B*t+(B-t)) := by
  constructor
  · intro h
    rw [hz]
    have hprod := mul_le_mul_of_nonneg_right hB' hy
    have hs : yn^2≤(1/40:ℚ)^2 := pow_le_pow_left₀ hy hy' 2
    nlinarith only [sq_nonneg (t-(1-yn)/2), hA, hprod, hy, hy', hs]
  · intro h
    have := mul_nonneg (show 0≤2*B-1 by linarith) (sub_nonneg.mpr h)
    nlinarith only [this, sq_nonneg (B-1/2), hA]

/-- Rational coefficient bounds sufficient for the second put. -/
def CallBounds (g : ℕ) := 13/25 ≤ callA g ∧ 1/2 ≤ callB g ∧ callB g ≤ 61/100

/-- A covariance proof of the second strike on any independent pair of
finite laws with the specified normalized means. Only monotonicity of the
test on the actual support rectangle is used. -/
theorem second_put_of_bounds (g : ℕ) (hg : 2≤g) (hbounds : CallBounds g) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z yn : ℚ) (hy : 0≤yn) (hy' : yn≤1/40) (hz : z=2-2*t-2*yn)
    (hw : ∀ i ∈ I, 0≤w i) (hv : ∀ j ∈ J, 0≤v j)
    (hw1 : ∑ i ∈ I, w i = 1) (hv1 : ∑ j ∈ J, v j = 1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hzm : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hJ : ∀ j ∈ J, j≤g)
    (f : ℕ → ℕ → ℚ) (hf : ∀ i ∈ I, ∀ j ∈ J, 0≤f i j)
    (hfi : ∀ j ∈ J, MonotoneOn (fun i => f i j) (I : Set ℕ))
    (hfj : ∀ i ∈ I, MonotoneOn (f i) (J : Set ℕ)) :
    0 ≤ ∑ j ∈ J, v j * ∑ i ∈ I, w i * f i j * putGap g (2*i+j) 0 i j 2 := by
  let X := fun i : ℕ => (i:ℚ)/g
  let A := callA g
  let B := callB g
  obtain ⟨hA,hB,hB'⟩ := hbounds
  have hco := strike_two_scalar A B t z yn hA hB hB' hy hy' hz
  have HG : (0:ℚ)<g := by positivity
  have hXm : Monotone X := fun _ _ hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) HG.le
  have hXu (j : ℕ) (hj : j∈J) : X j≤1 := by
    exact (div_le_one HG).mpr (by exact_mod_cast hJ j hj)
  let F := fun j => ∑ i ∈ I, w i*f i j
  have hF (j : ℕ) (hj : j∈J) : 0≤F j := sum_nonneg fun i hi => mul_nonneg (hw i hi) (hf i hi j hj)
  have hFm : MonotoneOn F (J : Set ℕ) := by
    intro j hj k hk hjk
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hfj i hi hj hk hjk) (hw i hi)
  have hrow (j : ℕ) (hj : j∈J) :
      F j*(A-2*B+2*B*t+(B-t)*X j) ≤
        ∑ i ∈ I, w i*f i j*putGap g (2*i+j) 0 i j 2 := by
    have H := centered_mono_nonneg I w (fun i => f i j) X t hw hw1 ht (hfi j hj) (hXm.monotoneOn _)
    have hfac : 0≤2*B-X j := by linarith only [hB,hXu j hj]
    have hl (i : ℕ) :
        (A-2*B+2*B*t+(B-t)*X j)+(2*B-X j)*(X i-t) ≤ putGap g (2*i+j) 0 i j 2 := by
      rw [putGap_two_eq_call]
      have h := binCall_tangent g (2*i+j) (by omega)
      push_cast at h
      dsimp [A,B,X]
      simp only [div_eq_mul_inv] at h ⊢
      linarith only [h]
    calc
      _ ≤ F j*(A-2*B+2*B*t+(B-t)*X j)+(∑ i ∈ I, w i*f i j*(X i-t))*(2*B-X j) :=
        le_add_of_nonneg_right (mul_nonneg H hfac)
      _ = ∑ i ∈ I, w i*f i j*((A-2*B+2*B*t+(B-t)*X j)+(2*B-X j)*(X i-t)) := by
        dsimp [F]
        rw [sum_mul,sum_mul,←sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hl i) (mul_nonneg (hw i hi) (hf i hi j hj))
  have hsum :
      0≤∑ j ∈ J, v j*F j*(A-2*B+2*B*t+(B-t)*X j) := by
    rcases le_total t B with hh | hh
    · have H := centered_mono_nonneg J v F X z hv hv1 hzm hFm (hXm.monotoneOn _)
      have hs := add_nonneg
        (mul_nonneg (sum_nonneg (fun j hj => mul_nonneg (hv j hj) (hF j hj))) (hco.1 hh))
        (mul_nonneg H (sub_nonneg.mpr hh))
      calc
        (0:ℚ) ≤ _ := hs
        _ = _ := by
          rw [sum_mul,sum_mul,←sum_add_distrib]
          exact sum_congr rfl fun j _ => by ring
    · apply sum_nonneg
      intro j hj
      apply mul_nonneg (mul_nonneg (hv j hj) (hF j hj))
      have h := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (hXu j hj))
      linarith only [h,hco.2 hh]
  exact hsum.trans (sum_le_sum fun j hj => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hrow j hj) (hv j hj))

theorem large_second_put (g : ℕ) (hg : 40≤g) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z yn : ℚ) (hy : 0≤yn) (hy' : yn≤1/40) (hz : z=2-2*t-2*yn)
    (hw : ∀ i ∈ I, 0≤w i) (hv : ∀ j ∈ J, 0≤v j)
    (hw1 : ∑ i ∈ I, w i = 1) (hv1 : ∑ j ∈ J, v j = 1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hzm : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hJ : ∀ j ∈ J, j≤g)
    (f : ℕ → ℕ → ℚ) (hf : ∀ i ∈ I, ∀ j ∈ J, 0≤f i j)
    (hfi : ∀ j ∈ J, MonotoneOn (fun i => f i j) (I : Set ℕ))
    (hfj : ∀ i ∈ I, MonotoneOn (f i) (J : Set ℕ)) :
    0 ≤ ∑ j ∈ J, v j * ∑ i ∈ I, w i * f i j * putGap g (2*i+j) 0 i j 2 :=
  second_put_of_bounds g (by omega) (call_bounds g hg) I J w v t z yn hy hy' hz hw hv
    hw1 hv1 ht hzm hJ f hf hfi hfj

end MO121687.TopHinge

end

section


namespace MO121687.TopHinge

open Finset

noncomputable def logMiss (g : ℕ) := (g:ℝ)*Real.log ((misses g:ℚ):ℝ)

private theorem logMiss_ge (g : ℕ) (hg : 40≤g) : logMiss 40 ≤ logMiss g := by
  have H (k : ℕ) : 40≤k → (misses 40)^40≤(misses k)^k := by
    intro hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (misses_self_pow_step n (by omega))
  have hp : (0:ℚ)<misses g := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1<g by omega)))
  apply Real.exp_le_exp.mp
  unfold logMiss
  rw [Real.exp_nat_mul, Real.exp_nat_mul,Real.exp_log (by norm_num [misses,hit]),
    Real.exp_log (by exact_mod_cast hp)]
  exact_mod_cast H g hg

/-- Joint scalar bound for any pair of tilted means T,Z with combined count
at least 39/20. The half-exponential tangent avoids differentiation. -/
theorem first_scalar (g : ℕ) (hg : 40≤g) (T Z : ℝ)
    (hT : T≤1) (hZ : Z≤1) (hW : 39/20≤2*T+Z) :
    (1-T)*(1-Z) ≤ Real.exp (logMiss g*(2*T+Z)) := by
  let W := 2*T+Z
  let c : ℝ := 39/20
  let a := logMiss 40
  have hW0 : c≤W := hW
  have hW1 : W≤3 := by dsimp [W]; linarith
  have ha : -(40:ℝ)/39 ≤ a := by
    have h := Real.log_le_sub_one_of_pos (x := (40:ℝ)/39) (by norm_num)
    rw [show (40:ℝ)/39=(39/40:ℝ)⁻¹ by norm_num, Real.log_inv] at h
    change -40/39 ≤ (40:ℝ)*Real.log (↑(misses 40):ℝ)
    norm_num [misses,hit] at h ⊢
    linarith
  have hhalf : (3-W)/(3-c) ≤ Real.exp (a*(W-c)/2) := by
    have ht := Real.add_one_le_exp (a*(W-c)/2)
    have hm := mul_nonneg (show 0≤a+40/39 by linarith) (sub_nonneg.mpr hW0)
    rw [show 3-c=(21:ℝ)/20 by norm_num [c]]
    apply (div_le_iff₀ (by norm_num)).mpr
    dsimp [c] at hm ht hW0 ⊢
    linarith only [hm,ht,hW0]
  have heq : Real.exp (a*c) = (39/40:ℝ)^78 := by
    have h : a*c = (78:ℕ)*Real.log ((39:ℝ)/40) := by norm_num [a,c,logMiss,misses,hit]; ring
    rw [h,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  have hs : ((3-W)/(3-c))^2 ≤ Real.exp (a*(W-c)) := by
    have hpos : 0 ≤ (3-W)/(3-c) := div_nonneg (sub_nonneg.mpr hW1) (by norm_num [c])
    have he := pow_le_pow_left₀ hpos hhalf 2
    rw [← Real.exp_nat_mul] at he
    calc
      _ ≤ _ := he
      _ = _ := by congr 1; push_cast; ring
  have hc : (3-c)^2/8 ≤ Real.exp (a*c) := by
    rw [heq]
    norm_num [c]
  calc
    _ ≤ (3-W)^2/8 := by dsimp [W]; nlinarith only [sq_nonneg (2*(1-T)-(1-Z))]
    _ = ((3-c)^2/8)*(((3-W)/(3-c))^2) := by norm_num [c]; ring
    _ ≤ Real.exp (a*c)*Real.exp (a*(W-c)) :=
      mul_le_mul hc hs (sq_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (a*W) := by rw [←Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (logMiss_ge _ hg)
      (by dsimp [W]; linarith))

/-- Scalar comparison for a lower bound on the total tilted mean. -/
def FirstCurve (g : ℕ) (c : ℚ) := ∀ T Z : ℝ, T≤1 → Z≤1 → (c:ℝ)≤2*T+Z →
    (1-T)*(1-Z) ≤ Real.exp (logMiss g*(2*T+Z))

theorem large_first_curve (g : ℕ) (hg : 40≤g) : FirstCurve g (39/20) := by
  intro T Z hT hZ hW
  apply first_scalar g hg T Z hT hZ
  push_cast at hW
  exact hW

private def mass (I : Finset ℕ) (w f : ℕ → ℚ) := ∑ i ∈ I, w i*f i

private def numOne (I : Finset ℕ) (w f : ℕ → ℚ) (g : ℕ) :=
  ∑ i ∈ I, w i*f i*(1-(i:ℚ)/g)

private def denOne (I : Finset ℕ) (w f : ℕ → ℚ) (g a : ℕ) :=
  ∑ i ∈ I, w i*f i*misses g^(a*i)

private theorem tilt_bound (I : Finset ℕ) (w f : ℕ → ℚ) (g a : ℕ) (hg : 2≤g)
    (hw : ∀ i ∈ I, 0≤w i) (hf : ∀ i ∈ I, 0≤f i) (hI : ∀ i ∈ I, i≤g)
    (hfm : MonotoneOn f (I : Set ℕ)) (hw1 : ∑ i ∈ I, w i=1)
    (t : ℚ) (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hpos : 0<mass I w f) :
    ∃ T : ℚ, t≤T ∧ T≤1 ∧ numOne I w f g=mass I w f*(1-T) ∧
      (mass I w f:ℝ)*Real.exp (logMiss g*(a:ℝ)*(T:ℝ)) ≤ (denOne I w f g a:ℝ) := by
  let M := mass I w f
  let X := fun i : ℕ => (i:ℚ)/g
  let T := (∑ i ∈ I, w i*f i*X i)/M
  have hg' : (0:ℚ)<g := by positivity
  have hX (i : ℕ) (hi : i∈I) : X i≤1 := (div_le_one hg').mpr (by exact_mod_cast hI i hi)
  have hXm : Monotone X := fun _ _ hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) hg'.le
  have hsum : ∑ i ∈ I, w i*f i*X i=M*T := by dsimp [T]; field_simp [ne_of_gt hpos,M]
  have hM : 0<M := hpos
  have ht' : t≤T := by
    have H := centered_mono_nonneg I w f X t hw hw1 ht hfm (hXm.monotoneOn _)
    simp_rw [mul_sub] at H
    rw [sum_sub_distrib,←sum_mul,hsum] at H
    change 0≤ M*T-M*t at H
    exact le_of_mul_le_mul_left (sub_nonneg.mp H) hM
  have hT : T≤1 := by
    apply le_of_mul_le_mul_left _ hM
    rw [←hsum,mul_one]
    exact sum_le_sum fun i hi => mul_le_of_le_one_right (mul_nonneg (hw i hi) (hf i hi)) (hX _ hi)
  refine ⟨T,ht',hT,?_,?_⟩
  · unfold numOne
    simp_rw [mul_sub,mul_one]
    rw [sum_sub_distrib]
    change M - (∑ i ∈ I, w i*f i*X i)=M-M*T
    rw [hsum]
  let C := logMiss g*(a:ℝ)
  have hp : 0<(misses g:ℚ) := sub_pos.mpr ((div_lt_one hg').mpr (by exact_mod_cast (show 1<g by omega)))
  have hpower (i : ℕ) : Real.exp (C*(X i:ℝ))=((misses g:ℚ):ℝ)^(a*i) := by
    have h : C*(X i:ℝ) = ((a*i:ℕ):ℝ)*Real.log ((misses g:ℚ):ℝ) := by
      dsimp [C,X,logMiss]
      push_cast
      field_simp
    rw [h,Real.exp_nat_mul,Real.exp_log (by exact_mod_cast hp)]
  have hj (i : ℕ) :
      Real.exp (C*(T:ℝ))*(1+C*((X i:ℝ)-T)) ≤ ((misses g:ℚ):ℝ)^(a*i) := by
    rw [←hpower,show C*(X i:ℝ)=C*(T:ℝ)+C*((X i:ℝ)-T) by ring,Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith only [Real.add_one_le_exp (C*((X i:ℝ)-T))]
  have H (i : ℕ) (hi : i∈I) := mul_le_mul_of_nonneg_left (hj i)
      (show 0≤((w i*f i:ℚ):ℝ) by exact_mod_cast mul_nonneg (hw i hi) (hf i hi))
  have H' := sum_le_sum H
  have hcenter : ∑ i ∈ I, w i*f i*(X i-T)=0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,←sum_mul,hsum]
    change M*T-M*T=0
    ring
  have hcent' : ∑ i ∈ I, ((w i*f i:ℚ):ℝ)*((X i:ℝ)-T)=0 := by exact_mod_cast hcenter
  have hmass' : ∑ i ∈ I, ((w i*f i:ℚ):ℝ)=(M:ℝ) := by exact_mod_cast (rfl : (∑ i ∈ I,w i*f i)=M)
  have hid (i : ℕ) : ((w i*f i:ℚ):ℝ)*(Real.exp (C*T)*(1+C*((X i:ℝ)-T))) =
      ((w i*f i:ℚ):ℝ)*Real.exp (C*T) + (((w i*f i:ℚ):ℝ)*((X i:ℝ)-T))*(Real.exp (C*T)*C) := by ring
  simp_rw [hid] at H'
  rw [sum_add_distrib,←sum_mul,←sum_mul,hcent',hmass',zero_mul,add_zero] at H'
  calc
    _ ≤ _ := H'
    _ = _ := by unfold denOne; push_cast; rfl


private theorem num_bounds (I : Finset ℕ) (w f : ℕ → ℚ) (g : ℕ) (hg : 0<g)
    (hw : ∀ i ∈ I, 0≤w i) (hf : ∀ i ∈ I, 0≤f i) (hI : ∀ i ∈ I, i≤g) :
    0≤numOne I w f g ∧ numOne I w f g≤mass I w f := by
  constructor
  · exact sum_nonneg fun i hi => mul_nonneg (mul_nonneg (hw i hi) (hf i hi))
      (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hI i hi)))
  · exact sum_le_sum fun i hi => mul_le_of_le_one_right (mul_nonneg (hw i hi) (hf i hi))
      (sub_le_self _ (by positivity))

private theorem den_nonneg (I : Finset ℕ) (w f : ℕ → ℚ) (g a : ℕ) (hg : 0<g)
    (hw : ∀ i ∈ I, 0≤w i) (hf : ∀ i ∈ I, 0≤f i) : 0≤denOne I w f g a :=
  sum_nonneg fun i hi => mul_nonneg (mul_nonneg (hw i hi) (hf i hi)) (pow_nonneg (misses_nonneg _ hg) _)

private theorem pair_first_put (g : ℕ) (hg : 2≤g) (c : ℚ) (hcurve : FirstCurve g c) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z : ℚ) (htz : c≤2*t+z)
    (hw : ∀ i ∈ I, 0≤w i) (hv : ∀ j ∈ J, 0≤v j)
    (hw1 : ∑ i ∈ I, w i=1) (hv1 : ∑ j ∈ J, v j=1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hz : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hI : ∀ i ∈ I, i≤g) (hJ : ∀ j ∈ J, j≤g)
    (f h : ℕ → ℚ) (hf : ∀ i ∈ I, 0≤f i) (hh : ∀ j ∈ J, 0≤h j)
    (hfm : MonotoneOn f (I : Set ℕ)) (hhm : MonotoneOn h (J : Set ℕ)) :
    numOne I w f g*numOne J v h g ≤ denOne I w f g 2*denOne J v h g 1 := by
  have ⟨hn,hnu⟩ := num_bounds I w f g (by omega) hw hf hI
  have ⟨hn',hnu'⟩ := num_bounds J v h g (by omega) hv hh hJ
  have hd := den_nonneg I w f g 2 (by omega) hw hf
  have hd' := den_nonneg J v h g 1 (by omega) hv hh
  by_cases hM : 0<mass I w f
  swap
  · rw [show numOne I w f g=0 by linarith,zero_mul]
    exact mul_nonneg hd hd'
  by_cases hN : 0<mass J v h
  swap
  · rw [show numOne J v h g=0 by linarith,mul_zero]
    exact mul_nonneg hd hd'
  obtain ⟨T,hT0,hT1,hTn,hTd⟩ := tilt_bound I w f g 2 hg hw hf hI hfm hw1 t ht hM
  obtain ⟨Z,hZ0,hZ1,hZn,hZd⟩ := tilt_bound J v h g 1 hg hv hh hJ hhm hv1 z hz hN
  have hW : (c:ℝ)≤2*(T:ℝ)+Z := by
    have h : (c:ℝ) ≤ ((2*T+Z:ℚ):ℝ) := Rat.cast_le.mpr (by linarith)
    push_cast at h
    exact h
  have H := hcurve T Z (by exact_mod_cast hT1) (by exact_mod_cast hZ1) hW
  have hmn : (0:ℝ)≤(mass I w f:ℝ)*(mass J v h:ℝ) := by exact_mod_cast mul_nonneg hM.le hN.le
  have hc := mul_le_mul_of_nonneg_left H hmn
  have hmd : (0:ℝ) ≤ (denOne I w f g 2:ℝ) := by exact_mod_cast hd
  have hnd : (0:ℝ) ≤ (mass J v h:ℝ)*Real.exp (logMiss g*1*(Z:ℝ)) :=
    mul_nonneg (by exact_mod_cast hN.le) (Real.exp_pos _).le
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at hTd hZd
  have H' := mul_le_mul hTd hZd hnd hmd
  rw [hTn,hZn]
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  calc
    _ = ((mass I w f:ℝ)*(mass J v h:ℝ))*((1-T)*(1-Z)) := by ring
    _ ≤ _ := hc
    _ = ((mass I w f:ℝ)*Real.exp (logMiss g*2*(T:ℝ)))*
         ((mass J v h:ℝ)*Real.exp (logMiss g*1*(Z:ℝ))) := by
           rw [show logMiss g*(2*(T:ℝ)+Z)=logMiss g*2*T+logMiss g*1*Z by ring,Real.exp_add]
           ring
    _ ≤ _ := H'


/-- The first put on an independent pair with normalized means satisfying
the top-group count condition. Both one-dimensional tilted tests are allowed
to vary; the final tensor argument uses the actual increasing test f. -/
theorem first_put_of_curve (g : ℕ) (hg : 2≤g) (c : ℚ) (hcurve : FirstCurve g c) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z : ℚ) (htz : c≤2*t+z)
    (hw : ∀ i ∈ I, 0≤w i) (hv : ∀ j ∈ J, 0≤v j)
    (hw1 : ∑ i ∈ I, w i=1) (hv1 : ∑ j ∈ J, v j=1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hz : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hI : ∀ i ∈ I, i≤g) (hJ : ∀ j ∈ J, j≤g)
    (f : ℕ → ℕ → ℚ) (hf : ∀ i ∈ I, ∀ j ∈ J, 0≤f i j)
    (hfi : ∀ j ∈ J, MonotoneOn (fun i => f i j) (I : Set ℕ))
    (hfj : ∀ i ∈ I, MonotoneOn (f i) (J : Set ℕ)) :
    0 ≤ ∑ j ∈ J, v j * ∑ i ∈ I, w i * f i j * putGap g (2*i+j) 0 i j 1 := by
  let N := fun j => numOne I w (fun i => f i j) g
  let D := fun j => denOne I w (fun i => f i j) g 2
  let A := numOne J v D g
  let B := denOne J v D g 1
  let F := numOne J v N g
  have hg' : (0:ℚ)<g := by positivity
  have hp : (0:ℚ)<misses g := sub_pos.mpr ((div_lt_one hg').mpr (by exact_mod_cast (show 1<g by omega)))
  have hp' : misses g≤1 := sub_le_self _ (by unfold hit; positivity)
  have hn j hj := (num_bounds I w (fun i => f i j) g (by omega) hw (fun i hi => hf i hi j hj) hI).1
  have hd j hj := den_nonneg I w (fun i => f i j) g 2 (by omega) hw (fun i hi => hf i hi j hj)
  have hDm : MonotoneOn D (J : Set ℕ) := by
    intro j hj k hk hjk
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hfj i hi hj hk hjk) (hw _ hi)) (pow_nonneg hp.le _)
  have hrow (j : ℕ) (hj : j∈J) : N j*A≤D j*B :=
    pair_first_put g hg c hcurve I J w v t z htz hw hv hw1 hv1 ht hz hI hJ
      (fun i => f i j) D (fun i hi => hf i hi j hj) hd (hfi j hj) hDm
  have hV (j : ℕ) (hj : j∈J) : 0≤v j*(1-(j:ℚ)/g) :=
    mul_nonneg (hv _ hj) (sub_nonneg.mpr ((div_le_one hg').mpr (by exact_mod_cast hJ j hj)))
  have fold (q : ℕ → ℚ) (c : ℚ) : numOne J v q g*c =
      ∑ j ∈ J, (q j*c)*(v j*(1-(j:ℚ)/g)) := by
    unfold numOne
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have hab : F*A ≤ A*B := by
    change numOne J v N g*A ≤ numOne J v D g*B
    rw [fold,fold]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hrow j hj) (hV j hj)
  have hA : 0≤A := (num_bounds J v D g (by omega) hv hd hJ).1
  have hB : 0≤B := den_nonneg J v D g 1 (by omega) hv hd
  have hFB : F≤B := by
    by_cases hA' : 0<A
    · rw [mul_comm A B] at hab
      exact le_of_mul_le_mul_right hab hA'
    · have hzA : A=0 := by linarith
      have Hrow (j : ℕ) (hj : j∈J) : N j*misses g^(2*g)≤D j := by
        change (∑ i ∈ I, w i*f i j*(1-(i:ℚ)/g))*misses g^(2*g)≤_
        rw [sum_mul]
        apply sum_le_sum
        intro i hi
        have hm := mul_le_of_le_one_left (pow_nonneg hp.le (2*g))
          (sub_le_self 1 (show 0≤(i:ℚ)/g by positivity))
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i hi) (hf i hi j hj))
        exact hm.trans (pow_le_pow_of_le_one hp.le hp' (by have := hI i hi; omega))
      have H : F*misses g^(2*g)≤A := by
        change numOne J v N g*misses g^(2*g)≤numOne J v D g
        rw [fold]
        apply sum_le_sum
        intro j hj
        have h := mul_le_mul_of_nonneg_right (Hrow j hj) (hV j hj)
        calc
          _ ≤ _ := h
          _ = _ := by ring
      rw [hzA] at H
      exact (nonpos_of_mul_nonpos_left H (pow_pos hp _)).trans hB
  have he (j : ℕ) : (∑ i ∈ I, w i*f i j*putGap g (2*i+j) 0 i j 1) =
      D j*misses g^j-N j*(1-(j:ℚ)/g) := by
    simp_rw [putGap_one,pow_add]
    dsimp [D,N,denOne,numOne]
    rw [sum_mul,sum_mul,←sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [he,mul_sub]
  rw [sum_sub_distrib]
  have final : (∑ j ∈ J, v j*(D j*misses g^j))-(∑ j ∈ J, v j*(N j*(1-(j:ℚ)/g)))=B-F := by
    simp [B,F,numOne,denOne,mul_assoc]
  simp only [mul_sub] at final
  rw [final]
  exact sub_nonneg.mpr hFB


/-- Every degree of the q=0 local gain under any nonnegative increasing
exterior test and independent marginals with the stated means. -/
theorem qZero_grid_of_curves (g d : ℕ) (hg : 2≤g) (c : ℚ) (hcurve : FirstCurve g c) (hbounds : CallBounds g) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z yn : ℚ) (htz : c≤2*t+z) (hy : 0≤yn) (hy' : yn≤1/40) (hz : z=2-2*t-2*yn)
    (hw : ∀ i ∈ I, 0≤w i) (hv : ∀ j ∈ J, 0≤v j)
    (hw1 : ∑ i ∈ I, w i=1) (hv1 : ∑ j ∈ J, v j=1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hzm : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hI : ∀ i ∈ I, i≤g) (hJ : ∀ j ∈ J, j≤g)
    (f : ℕ×ℕ → ℚ) (hf : ∀ i ∈ I×ˢJ, 0≤f i) (hfm : MonotoneOn f (↑(I×ˢJ) : Set (ℕ×ℕ))) :
    0 ≤ ∑ x ∈ I×ˢJ, (w x.1*v x.2)*f x*localGap g (2*x.1+x.2) d 0 x.1 x.2 := by
  apply localGap_nonneg_of_two_puts (I×ˢJ) (fun x => w x.1*v x.2) f g (3*g)
    (by omega) Prod.fst Prod.snd (fun x => 2*x.1+x.2)
    (fun _ _ => rfl) _ _ _ hf hfm _ d
  · intro x hx
    have ⟨hi,hj⟩ := mem_product.mp hx
    have := hI _ hi
    have := hJ _ hj
    omega
  · intro x _ y _ hxy
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 hxy.1) hxy.2
  · intro x hx
    have ⟨hi,hj⟩ := mem_product.mp hx
    exact mul_nonneg (hw _ hi) (hv _ hj)
  · intro k hk F hF hFm
    let H := fun i j => F (i,j)
    have hHp (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈J) : 0≤H i j :=
      hF _ (mem_product.mpr ⟨hi,hj⟩)
    have hHi (j : ℕ) (hj : j∈J) : MonotoneOn (fun i => H i j) (I : Set ℕ) := by
      intro i hi i' hi' hii
      exact hFm (mem_product.mpr ⟨hi,hj⟩) (mem_product.mpr ⟨hi',hj⟩) (Prod.mk_le_mk.mpr ⟨hii,le_rfl⟩)
    have hHj (i : ℕ) (hi : i∈I) : MonotoneOn (H i) (J : Set ℕ) := by
      intro j hj j' hj' hjj
      exact hFm (mem_product.mpr ⟨hi,hj⟩) (mem_product.mpr ⟨hi,hj'⟩) (Prod.mk_le_mk.mpr ⟨le_rfl,hjj⟩)
    have test : 0 ≤ ∑ j ∈ J, v j * ∑ i ∈ I, w i * H i j * putGap g (2*i+j) 0 i j k := by
      rcases (by simpa using hk : k=1 ∨ k=2) with rfl | rfl
      · exact first_put_of_curve g hg c hcurve I J w v t z htz hw hv hw1 hv1 ht hzm hI hJ H hHp hHi hHj
      · exact second_put_of_bounds g hg hbounds I J w v t z yn hy hy' hz hw hv hw1 hv1 ht hzm hJ H hHp hHi hHj
    calc
      (0:ℚ) ≤ _ := test
      _ = _ := by
        rw [sum_product,sum_comm]
        apply sum_congr rfl
        intro j hj
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by dsimp [H]; ring

theorem large_first_put (g : ℕ) (hg : 40≤g) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z : ℚ) (htz : 39/20≤2*t+z)
    (hw : ∀ i ∈ I, 0≤w i) (hv : ∀ j ∈ J, 0≤v j)
    (hw1 : ∑ i ∈ I, w i=1) (hv1 : ∑ j ∈ J, v j=1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hz : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hI : ∀ i ∈ I, i≤g) (hJ : ∀ j ∈ J, j≤g)
    (f : ℕ → ℕ → ℚ) (hf : ∀ i ∈ I, ∀ j ∈ J, 0≤f i j)
    (hfi : ∀ j ∈ J, MonotoneOn (fun i => f i j) (I : Set ℕ))
    (hfj : ∀ i ∈ I, MonotoneOn (f i) (J : Set ℕ)) :
    0 ≤ ∑ j ∈ J, v j * ∑ i ∈ I, w i * f i j * putGap g (2*i+j) 0 i j 1 :=
  first_put_of_curve g (by omega) (39/20) (large_first_curve g hg) I J w v t z htz hw hv hw1 hv1
    ht hz hI hJ f hf hfi hfj

theorem large_qZero_grid (g d : ℕ) (hg : 40≤g) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z yn : ℚ) (hy : 0≤yn) (hy' : yn≤1/40) (hz : z=2-2*t-2*yn)
    (hw : ∀ i ∈ I, 0≤w i) (hv : ∀ j ∈ J, 0≤v j)
    (hw1 : ∑ i ∈ I, w i=1) (hv1 : ∑ j ∈ J, v j=1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hzm : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hI : ∀ i ∈ I, i≤g) (hJ : ∀ j ∈ J, j≤g)
    (f : ℕ×ℕ → ℚ) (hf : ∀ i ∈ I×ˢJ, 0≤f i) (hfm : MonotoneOn f (↑(I×ˢJ) : Set (ℕ×ℕ))) :
    0 ≤ ∑ x ∈ I×ˢJ, (w x.1*v x.2)*f x*localGap g (2*x.1+x.2) d 0 x.1 x.2 :=
  qZero_grid_of_curves g d (by omega) (39/20) (large_first_curve g hg) (call_bounds g hg)
    I J w v t z yn (by linarith) hy hy' hz hw hv hw1 hv1 ht hzm hI hJ f hf hfm

end MO121687.TopHinge

end

section


namespace MO121687.Full
open Finset
open MO121687.TopHinge

/-- Sufficient first-put and second-put scalar estimates on the true hypergeometric grid. -/
theorem qZero_cert_of_curves (k g n s : ℕ) (hn : k+g=n) (hg : 2≤g) (hn40 : 40≤n)
    (c : ℚ) (hcurve : FirstCurve g c) (hbounds : CallBounds g) (hc : c≤2-2/(n:ℚ)) (hs : s<n)
    (hq : baseline n s=0) : ComponentCertificate k g 0 s (singletons n s) := by
  classical
  subst n
  let n := k+g
  let b := singletons n s
  have hn0 : 0<n := by dsimp [n]; omega
  have hbform : b=2*(n-1-s) := by
    have H := Nat.mod_add_div (baseSlots n s) n
    change (baseSlots n s)/n=0 at hq
    rw [hq, Nat.mul_zero, Nat.add_zero] at H
    exact H
  have hb : b≤n := (Nat.mod_lt _ hn0).le
  have hs' : s≤n := hs.le
  have hrel : (b:ℚ)/n = 2-2*((s:ℚ)/n)-2*(1/n) := by
    have H : b+2*s+2=2*n := by omega
    have H' : (b:ℚ)+2*s+2=2*n := by exact_mod_cast H
    field_simp
    linarith
  let I := layerSupport k g s
  let J := layerSupport k g b
  let w := layerProb k g s
  let v := layerProb k g b
  intro d _ T hT hUp
  change T⊆I×ˢJ at hT
  let f := fun x : ℕ×ℕ => if x∈T then (1:ℚ) else 0
  have hf : ∀ x ∈ I×ˢJ, 0≤f x := by intro x _; dsimp [f]; split <;> norm_num
  have hfm : MonotoneOn f (↑(I×ˢJ):Set (ℕ×ℕ)) := by
    intro x hx y hy hxy
    by_cases hx' : x∈T
    · rw [show f x=1 by simp [f,hx'], show f y=1 by simp [f,hUp hx' hy hxy]]
    · simpa [f,hx'] using hf y hy
  have hI (i : ℕ) (hi : i∈I) : i≤g := (mem_filter.mp hi).2.1
  have hJ (j : ℕ) (hj : j∈J) : j≤g := (mem_filter.mp hj).2.1
  have hy : (1:ℚ)/n≤1/40 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast (show 40≤n by dsimp [n];omega)
  have H := qZero_grid_of_curves g d hg c hcurve hbounds I J w v ((s:ℚ)/n) ((b:ℚ)/n) (1/n)
    (by rw [hrel];
        have hc' : c≤2-2/(n:ℚ) := hc; simp only [div_eq_mul_inv] at hc' ⊢; linarith only [hc'])
    (by positivity) hy hrel
    (fun i _ => layerProb_nonneg k g s i) (fun j _ => layerProb_nonneg k g b j)
    (layerProb_mass _ _ _ hs') (layerProb_mass _ _ _ hb)
    (by simpa [I,w,n] using layerProb_mean k g s (by omega) hs')
    (by simpa [J,v,n] using layerProb_mean k g b (by omega) hb)
    hI hJ f hf hfm
  let term := fun x : ℕ×ℕ => w x.1*v x.2*localGap g (2*x.1+x.2) d 0 x.1 x.2
  have restrict :
      (∑ x ∈ I×ˢJ, w x.1*v x.2*f x*localGap g (2*x.1+x.2) d 0 x.1 x.2) =
        ∑ x ∈ T, term x := by
    rw [←sum_subset hT]
    · apply sum_congr rfl
      intro x hx
      simp [f,hx,term]
    · intro x _ hx
      simp [f,hx]
  rw [restrict] at H
  have hn1 : (n.choose s:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hs').ne'
  have hn2 : (n.choose b:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hb).ne'
  calc
    (0:ℚ) ≤ (∑ x ∈ T, term x)*((n.choose s:ℚ)*(n.choose b:ℚ)) :=
      mul_nonneg H (by positivity)
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      change ((layerWeight k g s x.1/(n.choose s:ℚ))*(layerWeight k g b x.2/(n.choose b:ℚ))*
          localGap g (2*x.1+x.2) d 0 x.1 x.2)*((n.choose s:ℚ)*(n.choose b:ℚ)) =
        (layerWeight k g s x.1*layerWeight k g b x.2)*localGap g (totalSlots 0 g x.1 x.2) d 0 x.1 x.2
      simp only [totalSlots, Nat.zero_mul, Nat.zero_add]
      field_simp

theorem large_qZero_cert (k g n s : ℕ) (hn : k+g=n) (hg : 40≤g) (hs : s<n)
    (hq : baseline n s=0) : ComponentCertificate k g 0 s (singletons n s) := by
  have hn40 : 40≤n := by omega
  have hy : (1:ℚ)/n≤1/40 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn40)
  apply qZero_cert_of_curves k g n s hn (by omega) hn40 (39/20)
    (large_first_curve g hg) (call_bounds g hg) _ hs hq
  rw [show (2:ℚ)/n=2*(1/n) by ring]
  linarith

end MO121687.Full

end

section


namespace MO121687.Full

/-- Non-dense, small-top arithmetic. A partial cut is allowed below
40; at and above 40 every top group is covered. -/
def RemainingGrid : Prop :=
  ∀ k g n s : ℕ, 5≤n → k+g=n → (n<40 → 2≤k) → 2≤g → g<40 → s<n →
    baseline n s=0 → 34*(s-1)<31*(n-1) →
    ComponentCertificate k g 0 s (singletons n s)

private theorem zero_of_remaining (remaining : RemainingGrid) (k g n s : ℕ) (hn : 5≤n)
    (hng : k+g=n) (hcut : n<40 → 2≤k) (hg : 2≤g) (hs : s<n) (hq : baseline n s=0) :
    ComponentCertificate k g 0 s (singletons n s) := by
  by_cases hbig : 40≤g
  · exact large_qZero_cert k g n s hng hbig hs hq
  by_cases hdense : 31*(n-1)≤34*(s-1)
  · exact dense_zero_certificate hg (by omega) (by simpa only [hng] using hdense)
  exact remaining k g n s hn hng hcut hg (by omega) hs hq (by omega)

/-- Exact registered root after closing rectangular rounding, baseline-one,
large-top and dense-doubled cases. Remaining hypotheses are concrete
small-top upper-set weights and low-dimensional endpoint coefficients. -/
theorem root_from_remaining (four : EndpointFour)
    (ends : ∀ n, 4≤n → n<40 → Endpoint n) (remaining : RemainingGrid) :
    OMA.R_mo_121687_R1.RootStatement := by
  refine root_from_certificates four ?_ ends ?_
  · intro n hn _ k g s hng hcut hg hs hq
    exact zero_of_remaining remaining k g n s hn hng (fun _=>hcut) hg hs hq
  · intro n hn k g s hng _ hg hs hq
    exact zero_of_remaining remaining k g n s (by omega) hng (by omega) hg hs hq

end MO121687.Full

end

section


namespace MO121687.Full
open MvPolynomial Finset

private def eTwo {R : Type*} [CommRing R] (a b c d : R) :=
  a*b+a*c+a*d+b*c+b*d+c*d

private def eThree {R : Type*} [CommRing R] (a b c d : R) :=
  a*b*c+a*b*d+a*c*d+b*c*d

private def rawFour {R : Type*} [CommRing R] (a b c d : R) :=
  2*(a*b*c*d)*eTwo a b c d +
  6*(a*b*c*d)*(a^2+b^2+c^2+d^2) +
  eTwo (a^2) (b^2) (c^2) (d^2)*eTwo a b c d +
  6*eThree (a^2) (b^2) (c^2) (d^2)

/-- Factor selected-subset contributions before expanding in the gaps. -/
private theorem mixture4_formula {σ : Type*} (a b c d : Poly σ) :
    mixture 4 [a,b,c,d] = C (1/96:ℚ)*rawFour a b c d := by
  have hsix : C (1/6:ℚ)*(6:Poly σ)=1 := by
    rw [show (6:Poly σ)=C (6:ℚ) by exact (C_eq_coe_nat 6).symm,←map_mul]
    norm_num
  have h16 : (C (1/16:ℚ):Poly σ)=C (1/96:ℚ)*6 := by
    rw [show (6:Poly σ)=C (6:ℚ) by exact (C_eq_coe_nat 6).symm,←map_mul]
    norm_num
  norm_num [mixture,profile,baseSlots,baseline,singletons,sum_range_succ,component,elem,
    Nat.choose,rawFour,eTwo,eThree]
  rw [h16]
  linear_combination (norm:=(unfold eTwo; ring)) C (1/96:ℚ)*
    ((a*b*c*d*eTwo a b c d)*2 + eTwo (a^2) (b^2) (c^2) (d^2)*eTwo a b c d)*hsix

/-- The positive homogeneous slices of the degree-six numerator. -/
private def fourNumerator {R : Type*} [CommSemiring R] (a b c d : R) : R :=
  a^4*b^2*1536 +
  a^4*b*(2048*c + 1024*d) +
  a^4*(2048*c^2 + 2048*c*d + 1536*d^2) +
  a^3*b^3*4224 +
  a^3*b^2*(8448*c + 4224*d) +
  a^3*b*(10240*c^2 + 10240*c*d + 6016*d^2) +
  a^3*(4096*c^3 + 6144*c^2*d + 5888*c*d^2 + 1920*d^3) +
  a^2*b^4*4176 +
  a^2*b^3*(11136*c + 5568*d) +
  a^2*b^2*(16896*c^2 + 16896*c*d + 8544*d^2) +
  a^2*b*(12288*c^3 + 18432*c^2*d + 15744*c*d^2 + 4800*d^3) +
  a^2*(3072*c^4 + 6144*c^3*d + 6912*c^2*d^2 + 3840*c*d^3 + 720*d^4) +
  a*b^5*1752 +
  a*b^4*(5840*c + 2920*d) +
  a*b^3*(10944*c^2 + 10944*c*d + 5104*d^2) +
  a*b^2*(11392*c^3 + 17088*c^2*d + 13536*c*d^2 + 3920*d^3) +
  a*b*(5632*c^4 + 11264*c^3*d + 11712*c^2*d^2 + 6080*c*d^3 + 1080*d^4) +
  a*(1024*c^5 + 2560*c^4*d + 3200*c^3*d^2 + 2240*c^2*d^3 + 720*c*d^4 + 72*d^5) +
  b^6*267 +
  b^5*(1068*c + 534*d) +
  b^4*(2420*c^2 + 2420*c*d + 1085*d^2) +
  b^3*(3232*c^3 + 4848*c^2*d + 3832*c*d^2 + 1108*d^3) +
  b^2*(2256*c^4 + 4512*c^3*d + 4728*c^2*d^2 + 2472*c*d^3 + 405*d^4) +
  b*(704*c^5 + 1760*c^4*d + 2272*c^3*d^2 + 1648*c^2*d^3 + 540*c*d^4 + 54*d^5) +
  (64*c^6 + 192*c^5*d + 336*c^4*d^2 + 352*c^3*d^3 + 180*c^2*d^4 + 36*c*d^5 + 3*d^6)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem fourNumerator_eq {R : Type*} [CommRing R] (a b c d : R) :
    3*(a+(a+b)+(a+b+c)+(a+b+c+d))^6-128*rawFour a (a+b) (a+b+c) (a+b+c+d) =
      fourNumerator a b c d := by
  unfold rawFour eTwo eThree fourNumerator
  ring

private theorem fourNumerator_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (a b c d : R) :
    φ (fourNumerator a b c d) = fourNumerator (φ a) (φ b) (φ c) (φ d) := by
  simp only [fourNumerator,map_add,map_mul,map_pow,map_ofNat]

private noncomputable def positiveSubsemiring (σ : Type*) : Subsemiring (Poly σ) where
  carrier := {p | Positive p}
  zero_mem' := Positive.zero
  one_mem' := Positive.one
  add_mem' := fun h k => h.add k
  mul_mem' := fun h k => h.mul k

private theorem fourNumerator_positive {σ : Type*} {a b c d : Poly σ}
    (ha : Positive a) (hb : Positive b) (hc : Positive c) (hd : Positive d) :
    Positive (fourNumerator a b c d) := by
  let a' : positiveSubsemiring σ := ⟨a,ha⟩
  let b' : positiveSubsemiring σ := ⟨b,hb⟩
  let c' : positiveSubsemiring σ := ⟨c,hc⟩
  let d' : positiveSubsemiring σ := ⟨d,hd⟩
  have h := (fourNumerator a' b' c' d').property
  change Positive ((positiveSubsemiring σ).subtype (fourNumerator a' b' c' d')) at h
  rw [fourNumerator_map] at h
  exact h

/-- All 84 coefficients of the full rounded four-input endpoint. -/
theorem four_endpoint : EndpointFour := by
  unfold EndpointFour fourList
  rw [below_iff]
  let a : Poly (Fin 4) := X 0
  let b : Poly (Fin 4) := X 1
  let c : Poly (Fin 4) := X 2
  let d : Poly (Fin 4) := X 3
  change Positive ((C (1/4:ℚ)*[a,a+b,a+b+c,a+b+c+d].sum)^6-
       mixture 4 [a,a+b,a+b+c,a+b+c+d])
  rw [mixture4_formula]
  simp only [List.sum_cons,List.sum_nil,add_zero,mul_pow,←map_pow]
  have h3 : (C ((1/4:ℚ)^6):Poly (Fin 4))=C (1/12288:ℚ)*3 := by
    rw [show (3:Poly (Fin 4))=C (3:ℚ) by exact (C_eq_coe_nat 3).symm,←map_mul]
    norm_num
  have h128 : (C (1/96:ℚ):Poly (Fin 4))=C (1/12288:ℚ)*128 := by
    rw [show (128:Poly (Fin 4))=C (128:ℚ) by exact (C_eq_coe_nat 128).symm,←map_mul]
    norm_num
  rw [h3,h128]
  convert (Positive.const (σ:=Fin 4) (show 0≤(1/12288:ℚ) by norm_num)).mul
      (fourNumerator_positive (a:=a) (b:=b) (c:=c) (d:=d)
        (Positive.var _) (Positive.var _) (Positive.var _) (Positive.var _)) using 1
  rw [←fourNumerator_eq]
  ring

end MO121687.Full

end

section


namespace MO121687.TopHinge

private theorem moderate_log_bounds (g : ℕ) (hg : 15≤g) :
    -(15:ℝ)/14 ≤ logMiss g ∧ logMiss g≤-1 := by
  have HG : (15:ℝ)≤g := by exact_mod_cast hg
  have hg' : (0:ℝ)<g := by linarith
  have hgm : (0:ℝ)<g-1 := by linarith
  have hp : (((misses g:ℚ):ℝ))=((g:ℝ)-1)/g := by
    unfold misses hit
    push_cast
    field_simp
  have hp0 : (0:ℝ)<(misses g:ℚ) := by rw [hp]; positivity
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp0)
  have hu := Real.log_le_sub_one_of_pos hp0
  rw [Real.log_inv] at hl
  unfold logMiss
  constructor
  · have H := mul_le_mul_of_nonneg_left hl hg'.le
    have hr : (g:ℝ)*((((misses g:ℚ):ℝ))⁻¹-1) ≤ (15:ℝ)/14 := by
      rw [hp]
      field_simp
      linarith
    linarith only [H,hr]
  · have H := mul_le_mul_of_nonneg_left hu hg'.le
    have hr : (g:ℝ)*(((misses g:ℚ):ℝ)-1) = -1 := by rw [hp]; field_simp; ring
    linarith only [H,hr]

/-- The global mean and merge size enter the first-put argument only through
this rational binomial probability inequality. -/
theorem moderate_first_curve (g n : ℕ) (hg : 15≤g) (hn : 40≤n)
    (hP : (1+2/(n:ℚ))/8 ≤ (misses g)^(2*g)) : FirstCurve g (2-2/(n:ℚ)) := by
  let a := logMiss g
  let c : ℝ := 2-2/(n:ℝ)
  let P : ℝ := ((misses g:ℚ):ℝ)^(2*g)
  obtain ⟨ha,ha'⟩ := moderate_log_bounds g hg
  have HN : (40:ℝ)≤n := by exact_mod_cast hn
  have hn' : (0:ℝ)<n := by linarith
  have hsmall : (2:ℝ)/n≤1/20 := by apply (div_le_iff₀ hn').mpr; linarith
  have hc1 : (39:ℝ)/20≤c := by dsimp [c]; linarith
  have hc2 : c≤2 := by dsimp [c]; exact sub_le_self _ (by positivity)
  have hp : (0:ℚ)<misses g := by
    unfold misses hit
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1<g by omega)))
  have hp' : 0<P := pow_pos (by exact_mod_cast hp) _
  have heq : Real.exp (2*a)=P := by
    have hh : 2*a=((2*g:ℕ):ℝ)*Real.log ((misses g:ℚ):ℝ) := by dsimp [a,logMiss]; push_cast; ring
    rw [hh,Real.exp_nat_mul,Real.exp_log (by exact_mod_cast hp)]
  have hc : (3-c)^2/8 ≤ Real.exp (a*c) := by
    have hpR : (1+2/(n:ℝ))/8 ≤ P := by
      have h := (Rat.cast_le (K:=ℝ)).mpr hP
      push_cast at h
      exact h
    have hb : 1+2/(n:ℝ) ≤ Real.exp (-(2/(n:ℝ))*a) := by
      have hh := mul_le_mul_of_nonneg_left ha' (show 0≤(2:ℝ)/n by positivity)
      linarith only [Real.add_one_le_exp (-(2/(n:ℝ))*a),hh]
    calc
      _ = ((1+2/(n:ℝ))/8)*(1+2/(n:ℝ)) := by dsimp [c]; ring
      _ ≤ P*Real.exp (-(2/(n:ℝ))*a) :=
        mul_le_mul hpR hb (by positivity) hp'.le
      _ = _ := by rw [←heq,←Real.exp_add]; congr 1; dsimp [c]; ring
  intro T Z hT hZ hW
  let W := 2*T+Z
  have hW0 : c≤W := by push_cast at hW; exact hW
  have hW1 : W≤3 := by dsimp [W]; linarith
  have hc3 : 0<3-c := by linarith
  have hhalf : (3-W)/(3-c) ≤ Real.exp (a*(W-c)/2) := by
    have hinv : (3:ℝ)/4 ≤ 1/(3-c) := (le_div_iff₀ hc3).mpr (by linarith)
    have hsum : 0≤1/(3-c)+a/2 := by dsimp [a]; linarith only [hinv,ha]
    have hh := mul_nonneg (sub_nonneg.mpr hW0) hsum
    calc
      _ = 1-(W-c)*(1/(3-c)) := by field_simp; ring
      _ ≤ _ := by linarith only [hh,Real.add_one_le_exp (a*(W-c)/2)]
  have hs : ((3-W)/(3-c))^2 ≤ Real.exp (a*(W-c)) := by
    have hh := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hW1) hc3.le) hhalf 2
    rw [←Real.exp_nat_mul] at hh
    calc
      _ ≤ _ := hh
      _ = _ := by congr 1; push_cast; ring
  calc
    _ ≤ (3-W)^2/8 := by dsimp [W]; nlinarith only [sq_nonneg (2*(1-T)-(1-Z))]
    _ = ((3-c)^2/8)*(((3-W)/(3-c))^2) := by field_simp
    _ ≤ Real.exp (a*c)*Real.exp (a*(W-c)) :=
      mul_le_mul hc hs (sq_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

theorem moderate_call_bounds (g : ℕ) (hg : 15≤g) : CallBounds g := by
  by_cases h : 40≤g
  · exact call_bounds g h
  have h39 : g≤39 := by omega
  interval_cases g <;> norm_num [CallBounds,callA,callB,misses,hit]

end MO121687.TopHinge

namespace MO121687.Full
open MO121687.TopHinge

/-- Analytic component certificate applicable even in finite-dimensional
ranges when the displayed rational comparison holds. -/
theorem moderate_qZero_cert (k g n s : ℕ) (hn : k+g=n) (hg : 15≤g) (hn40 : 40≤n)
    (hP : (1+2/(n:ℚ))/8 ≤ (misses g)^(2*g))
    (hs : s<n) (hq : baseline n s=0) : ComponentCertificate k g 0 s (singletons n s) :=
  qZero_cert_of_curves k g n s hn (by omega) hn40 (2-2/(n:ℚ))
    (moderate_first_curve g n hg hn40 hP) (moderate_call_bounds g hg) le_rfl hs hq

theorem moderate_qZero_nat (k g n s : ℕ) (hn : k+g=n) (hg : 15≤g) (hn40 : 40≤n)
    (hP : (n+2)*g^(2*g)≤8*n*(g-1)^(2*g))
    (hs : s<n) (hq : baseline n s=0) : ComponentCertificate k g 0 s (singletons n s) := by
  apply moderate_qZero_cert k g n s hn hg hn40 _ hs hq
  have h : ((n:ℚ)+2)*(g:ℚ)^(2*g) ≤ 8*n*((g:ℚ)-1)^(2*g) := by
    have h' := (Nat.cast_le (α:=ℚ)).mpr hP
    push_cast [Nat.cast_sub (show 1≤g by omega)] at h'
    exact h'
  have hm : misses g=((g:ℚ)-1)/g := by unfold misses hit; field_simp
  rw [hm,div_pow]
  field_simp
  linarith only [h]

theorem infinite_moderate_qZero (k g n s : ℕ) (hn : k+g=n) (hg : 15≤g) (hn229 : 229≤n)
    (hs : s<n) (hq : baseline n s=0) : ComponentCertificate k g 0 s (singletons n s) := by
  apply moderate_qZero_cert k g n s hn hg (by omega) _ hs hq
  have hlow (j : ℕ) : 15≤j → (misses 15)^15≤(misses j)^j := by
    intro hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact ih.trans (misses_self_pow_step j (by omega))
  have hP := pow_le_pow_left₀ (pow_nonneg (misses_nonneg 15 (by decide)) 15) (hlow g hg) 2
  have hN : (229:ℚ)≤n := by exact_mod_cast hn229
  have hy : (2:ℚ)/n≤2/229 := by apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN
  rw [Nat.mul_comm,pow_mul]
  apply le_trans _ hP
  have hh : ((1:ℚ)+2/229)/8≤((misses 15)^15)^2 := by norm_num [misses,hit]
  linarith

end MO121687.Full

end

section


namespace MO121687.Full

theorem endpoint_three_four : Endpoint 4 := by
  let f (i : Fin 4) : Poly (Fin 3) := if i=0 then MvPolynomial.X 0 else
    if i=1 then MvPolynomial.X 1 else if i=2 then MvPolynomial.X 2 else 0
  have hf (i : Fin 4) : Positive (f i) := by
    dsimp [f]
    split
    · exact Positive.var _
    · split
      · exact Positive.var _
      · split
        · exact Positive.var _
        · exact Positive.zero
  have H := four_endpoint.subst f hf
  have he : fourList.map (MvPolynomial.aeval f)=shape3 4 (MvPolynomial.X (0:Fin 3))
      (MvPolynomial.X (1:Fin 3)) (MvPolynomial.X (2:Fin 3)) := by
    simp [fourList,shape3,f,List.replicate_succ,
      show (1:Fin 4)≠0 by decide,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
      show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]
  rw [mixture_subst,he,map_pow,map_mul,MvPolynomial.aeval_C,map_list_sum,he] at H
  exact H

/-- The finite arithmetic on top groups below 40, after the dense and
moderate ranges have been closed. -/
def FiniteMiddleGrids : Prop :=
  ∀ e g n s : ℕ, 5≤n → n≤228 → e+g=n → (n<40 → 2≤e) →
    2≤g → g<40 → s<n → baseline n s=0 → 34*(s-1)<31*(n-1) →
    (15≤g → 40≤n → 8*n*(g-1)^(2*g)<(n+2)*g^(2*g)) →
    ComponentCertificate e g 0 s (singletons n s)

/-- The remaining uniform reference-grid range, namely the thirteen smallest
top sizes at n≥229. -/
def InfiniteSmallGrids : Prop :=
  ∀ n s g : ℕ, 229≤n → s≤n-1 → n≤2*s+1 → 34*(s-1)<31*(n-1) → 2≤g → g<15 →
    ComponentCertificate (n-g) g 0 s (2*n-2-2*s)

def ThreeEndpoints : Prop := ∀ n, 5≤n → n<40 → Endpoint n

/-- A connected three-premise reduction to the exact registered root.
The endpoint proof in dimension four is already unconditional. -/
theorem root_three_obligations (ends : ThreeEndpoints) (finite : FiniteMiddleGrids)
    (inf : InfiniteSmallGrids) : OMA.R_mo_121687_R1.RootStatement := by
  apply root_from_remaining four_endpoint
  · intro n hn hn'
    by_cases h : n=4
    · subst n; exact endpoint_three_four
    · exact ends n (by omega) hn'
  · intro e g n s hn he hcut hg hg' hs hq hd
    by_cases hfinite : n≤228
    · by_cases hmod : 15≤g ∧ 40≤n ∧ (n+2)*g^(2*g)≤8*n*(g-1)^(2*g)
      · exact moderate_qZero_nat e g n s he hmod.1 hmod.2.1 hmod.2.2 hs hq
      · exact finite e g n s hn hfinite he hcut hg hg' hs hq hd (by omega)
    · by_cases hmod : 15≤g
      · exact infinite_moderate_qZero e g n s he hmod (by omega) hs hq
      · have hbase : n*baseline n s+singletons n s=baseSlots n s := Nat.div_add_mod _ _
        rw [hq,mul_zero,zero_add] at hbase
        dsimp [baseSlots] at hbase
        have hbound : singletons n s<n := Nat.mod_lt _ (by omega)
        rw [show e=n-g by omega,show singletons n s=2*n-2-2*s by omega]
        exact inf n s g (by omega) (by omega) (by omega) hd hg (by omega)

end MO121687.Full

end

section


/-! Integer certificates for signed upper-set mass on finite rectangular grids. -/

namespace MO121687.GridDP

open MO121687.TopOrder
open scoped BigOperators

abbrev Grid := ℕ → ℕ → ℤ

/-- Weight of a row suffix, including the empty suffix when the cutoff is the width. -/
def suffix (b : ℕ) (w : Grid) (i c : ℕ) : ℤ :=
  ∑ j ∈ Finset.range b, if c ≤ j then w i j else 0

/-- Local Bellman inequalities. A candidate potential can be computed or supplied. -/
def Valid (a b : ℕ) (w p : Grid) : Prop :=
  (∀ j ∈ Finset.range (b+1), p 0 j ≤ 0) ∧
  (∀ i ∈ Finset.range a, ∀ j ∈ Finset.range b, p (i+1) j ≤ p (i+1) (j+1)) ∧
  (∀ i ∈ Finset.range a, ∀ j ∈ Finset.range (b+1),
    p (i+1) j ≤ p i j + suffix b w i j) ∧
  0 ≤ p a 0

instance (a b : ℕ) (w p : Grid) : Decidable (Valid a b w p) := by
  unfold Valid
  infer_instance

/-- A verified potential dominates the contribution of every nonincreasing
sequence of row cutoffs. -/
theorem path_nonneg {a b : ℕ} {w p : Grid} (hp : Valid a b w p) {c : ℕ → ℕ}
    (hb : ∀ i < a, c i ≤ b) (hc : ∀ k i, k < i → i < a → c i ≤ c k) :
    0 ≤ ∑ i ∈ Finset.range a, suffix b w i (c i) := by
  obtain ⟨h0,hm,hs,hfin⟩ := hp
  have aux : ∀ n ≤ a, ∀ j ≤ b, (∀ k < n, j ≤ c k) →
      p n j ≤ ∑ k ∈ Finset.range n, suffix b w k (c k) := by
    intro n
    induction n with
    | zero =>
      intro hn j hj _
      simpa using h0 j (Finset.mem_range.mpr (by omega))
    | succ n ih =>
      intro hn j hj hprev
      have hna : n < a := by omega
      have hcb := hb n hna
      have hjc := hprev n (by omega)
      have inc : ∀ v, j ≤ v → v ≤ b → p (n+1) j ≤ p (n+1) v := by
        intro v hjv
        induction v, hjv using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ v hjv ih =>
          intro hv
          exact (ih (by omega)).trans (hm n (Finset.mem_range.mpr hna) v
            (Finset.mem_range.mpr (by omega)))
      have hinc := inc (c n) hjc hcb
      rw [Finset.sum_range_succ]
      refine hinc.trans ((hs n (Finset.mem_range.mpr hna) (c n)
        (Finset.mem_range.mpr (by omega))).trans ?_)
      exact add_le_add (ih hna.le (c n) hcb (fun k hk => hc k n hk hna)) le_rfl
  exact hfin.trans (aux a le_rfl 0 (Nat.zero_le _) (fun k _ => Nat.zero_le _))

/-- Every upper subset has a suffix cutoff in every row; these cutoffs decrease
with the first coordinate. This connects the executable verifier to UpperMass. -/
theorem upperMass_of_valid {a b : ℕ} {w p : Grid} (hp : Valid a b w p) :
    UpperMass (Finset.range a ×ˢ Finset.range b) (fun z => w z.1 z.2) := by
  classical
  intro t hts ht
  let c : ℕ → ℕ := fun i => Nat.find (show ∃ j, j = b ∨ (i,j) ∈ t from ⟨b, Or.inl rfl⟩)
  have spec (i) : c i = b ∨ (i,c i) ∈ t := Nat.find_spec (p := fun j => j = b ∨ (i,j) ∈ t) _
  have lecut (i j) (h : j = b ∨ (i,j) ∈ t) : c i ≤ j := Nat.find_min' _ h
  have hcb (i) : c i ≤ b := lecut i b (Or.inl rfl)
  have hanti (k i : ℕ) (_hki : k < i) (hia : i < a) : c i ≤ c k := by
    rcases spec k with he | hmem
    · rw [he]; exact hcb _
    · apply lecut i (c k) (Or.inr ?_)
      exact ht hmem (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hia, (Finset.mem_product.mp (hts hmem)).2⟩) ⟨_hki.le, le_rfl⟩
  have hiff {i j : ℕ} (hi : i < a) (hj : j < b) : (i,j) ∈ t ↔ c i ≤ j := by
    refine ⟨fun h => lecut i j (Or.inr h), ?_⟩
    intro hle
    rcases spec i with he | hmem
    · omega
    · exact ht hmem (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,
        Finset.mem_range.mpr hj⟩) ⟨le_rfl,hle⟩
  have heq : (Finset.range a ×ˢ Finset.range b).filter (· ∈ t) = t := by
    ext z
    exact Finset.mem_filter.trans (and_iff_right_of_imp (@hts z))
  rw [← heq, Finset.sum_filter, Finset.sum_product]
  have hsum := path_nonneg hp (c := c) (fun i _ => hcb i) hanti
  refine hsum.trans_eq (Finset.sum_congr rfl ?_)
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp only [hiff (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]

/-- Compute the next row of lower bounds by one backwards scan, carrying both
the previous suffix cost and the best available cutoff. -/
def nextBounds (b : ℕ) (w : ℕ → ℤ) (prev : Array ℤ) : Array ℤ := Id.run do
  let mut suf : ℤ := 0
  let mut best : ℤ := prev[b]?.getD 0
  let mut rev : Array ℤ := #[best]
  for k in [:b] do
    let j := b - 1 - k
    suf := suf + w j
    best := min best (prev[j]?.getD 0 + suf)
    rev := rev.push best
  return rev.reverse

/-- The dynamic program, kept independent of the certificate soundness proof. -/
def bounds (a b : ℕ) (w : Grid) : Array (Array ℤ) := Id.run do
  let mut prev : Array ℤ := Array.replicate (b+1) 0
  let mut table := #[prev]
  for i in [:a] do
    prev := nextBounds b (w i) prev
    table := table.push prev
  return table

def entry (table : Array (Array ℤ)) (i j : ℕ) : ℤ := ((table[i]?.getD #[])[j]?).getD 0

/-- Audited computation validates every Bellman inequality for the generated
potential. Even a different or inefficient potential generator would be sound. -/
def check (a b : ℕ) (w : Grid) : Bool := decide (Valid a b w (entry (bounds a b w)))

theorem upperMass_of_check {a b : ℕ} {w : Grid} (h : check a b w = true) :
    UpperMass (Finset.range a ×ˢ Finset.range b) (fun z => w z.1 z.2) :=
  upperMass_of_valid (of_decide_eq_true h)

/-- An integer grid accepted by the verifier yields a rational signed-mass theorem. -/
theorem upperMass_rat_of_check {a b : ℕ} {w : Grid} (h : check a b w = true) :
    UpperMass (Finset.range a ×ˢ Finset.range b) (fun z => (w z.1 z.2 : ℚ)) := by
  intro t hts ht
  have hZ : 0 ≤ ∑ z ∈ t, w z.1 z.2 := upperMass_of_check h t hts ht
  change 0 ≤ ∑ z ∈ t, (w z.1 z.2 : ℚ)
  exact_mod_cast hZ

end MO121687.GridDP

end

section


/-! Directly verified row scan for fast computation of an upper-set minimum. -/

namespace MO121687.GridDP.Fast

open MO121687.TopOrder
open Finset

def read (a : Array ℤ) (j : ℕ) := a[j]?.getD 0

structure State where
  cost : ℤ
  values : Array ℤ

/-- Column k in the state uses the reversed column index b-k. -/
def scan (b : ℕ) (w : ℕ → ℤ) (prev : Array ℤ) : ℕ → State
  | 0 => ⟨0,#[read prev 0]⟩
  | k+1 =>
    let st := scan b w prev k
    let cost := st.cost + w (b-1-k)
    ⟨cost,st.values.push (min (read st.values k) (read prev (k+1)+cost))⟩

theorem scan_size (b : ℕ) (w : ℕ → ℤ) (p : Array ℤ) (k : ℕ) :
    (scan b w p k).values.size = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scan,ih]

theorem scan_stable (b : ℕ) (w : ℕ → ℤ) (p : Array ℤ) {i k : ℕ} (h : i ≤ k) :
    read (scan b w p k).values i = read (scan b w p i).values i := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hik ih =>
    simp only [scan,read,Array.getElem?_push,scan_size,show i ≠ k+1 by omega,ite_false]
    exact ih

theorem scan_last (b : ℕ) (w : ℕ → ℤ) (p : Array ℤ) (k : ℕ) :
    read (scan b w p (k+1)).values (k+1) =
      min (read (scan b w p k).values k)
        (read p (k+1)+(scan b w p (k+1)).cost) := by
  simp only [scan,read,Array.getElem?_push,scan_size,ite_true,Option.getD_some]

theorem suffix_end (b : ℕ) (w : Grid) (i : ℕ) : suffix b w i b = 0 := by
  unfold suffix
  apply sum_eq_zero
  intro j hj
  simp [Nat.not_le.mpr (mem_range.mp hj)]

theorem suffix_adj (b : ℕ) (w : Grid) (i j : ℕ) (hj : j < b) :
    suffix b w i j = suffix b w i (j+1)+w i j := by
  unfold suffix
  have hone : (∑ k ∈ range b, if j=k then w i k else 0) = w i j := by simp [hj]
  rw [← hone, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  by_cases he : j=k
  · subst k; simp
  · by_cases h : j ≤ k
    · have h' : j+1 ≤ k := by omega
      simp [h,h',he]
    · have h' : ¬j+1 ≤ k := by omega
      simp [h,h',he]

theorem scan_cost (b : ℕ) (w : Grid) (p : Array ℤ) (i : ℕ) {k : ℕ} (hk : k ≤ b) :
    (scan b (w i) p k).cost = suffix b w i (b-k) := by
  induction k with
  | zero => simp [scan,suffix_end]
  | succ k ih =>
    change (scan b (w i) p k).cost + w i (b-1-k) = _
    rw [ih (by omega), suffix_adj b w i (b-(k+1)) (by omega)]
    rw [show b-(k+1)+1=b-k by omega,show b-1-k=b-(k+1) by omega]

def rows (b : ℕ) (w : Grid) : ℕ → Array ℤ
  | 0 => Array.replicate (b+1) 0
  | i+1 => (scan b (w i) (rows b w i) b).values

/-- Only the final lower bound needs to be tested. -/
def check (a b : ℕ) (w : Grid) : Bool := decide (0 ≤ read (rows b w a) b)

theorem valid_of_check {a b : ℕ} {w : Grid} (h : check a b w = true) :
    Valid a b w (fun i j => read (rows b w i) (b-j)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    simp [rows,read,show b-j < b+1 by omega]
  · intro i _ j hj
    have hj' := mem_range.mp hj
    let k := b-(j+1)
    have he : b-j = k+1 := by dsimp [k]; omega
    change read (scan b (w i) (rows b w i) b).values (b-j) ≤
      read (scan b (w i) (rows b w i) b).values (b-(j+1))
    rw [he,scan_stable _ _ _ (show k+1 ≤ b by omega),scan_last,
      scan_stable _ _ _ (show b-(j+1) ≤ b by omega)]
    exact min_le_left _ _
  · intro i _ j hj
    have hle : j ≤ b := mem_range_succ_iff.mp hj
    change read (scan b (w i) (rows b w i) b).values (b-j) ≤
      read (rows b w i) (b-j) + suffix b w i j
    rw [scan_stable _ _ _ (Nat.sub_le _ _)]
    rcases hj' : b-j with _ | k
    · have je : j = b := by omega
      simp [scan,read,je,suffix_end]
    · rw [scan_last,scan_cost _ _ _ _ (by omega)]
      rw [show b-(k+1)=j by omega]
      exact min_le_right _ _
  · simpa [Nat.sub_zero] using (of_decide_eq_true h : 0 ≤ read (rows b w a) b)

theorem upperMass_rat_of_check {a b : ℕ} {w : Grid} (h : check a b w = true) :
    UpperMass (range a ×ˢ range b) (fun z => (w z.1 z.2 : ℚ)) := by
  intro t hts ht
  have hh : 0 ≤ ∑ z ∈ t, w z.1 z.2 := upperMass_of_valid (valid_of_check h) t hts ht
  change 0 ≤ ∑ z ∈ t, (w z.1 z.2 : ℚ)
  exact_mod_cast hh

end MO121687.GridDP.Fast

end

section


/-! Executable integer checks for the direct gaps in the two-subset top group. -/

namespace MO121687.TopBox

open MO121687.TopOrder MO121687.GridDP
open scoped BigOperators

/-- The factorial implementation avoids expanding Pascal recursion in the kernel. -/
def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial*(n-k).factorial) else 0

theorem binom_eq_choose (n k : ℕ) : binom n k = n.choose k := by
  by_cases hk : k ≤ n
  · simp [binom, hk, Nat.choose_eq_factorial_div_factorial hk]
  · simp [binom, hk, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

/-- Denominator-cleared degree-d gain for one top-group count pair.
For d ≥ 2 the natural subtraction at L < 3 agrees with the zero convention. -/
def gap (g d u v : ℕ) : ℤ :=
  let L := 2*u+v
  (((g-1)^d*g^2*binom L d : ℕ) : ℤ) -
    ((g^d*((g-u)*(g-v)*binom L d + u*(g-v)*binom (L-2) d +
      (g-u)*v*binom (L-1) d + u*v*binom (L-3) d) : ℕ) : ℤ)

def weight (a : Array ℕ) (i : ℕ) : ℕ := a[i]?.getD 0

def signedGap (g d : ℕ) (us vs : Array ℕ) (i j : ℕ) : ℤ :=
  (weight us i : ℤ) * weight vs j * gap g d i j

/-- Test a single signed grid, using pointwise positivity when available. -/
def certGrid (a b : ℕ) (w : Grid) : Bool :=
  decide (∀ i ∈ Finset.range a, ∀ j ∈ Finset.range b, 0 ≤ w i j) || check a b w

theorem upperMass_of_certGrid {a b : ℕ} {w : Grid} (h : certGrid a b w = true) :
    UpperMass (Finset.range a ×ˢ Finset.range b) (fun z => (w z.1 z.2 : ℚ)) := by
  rcases Bool.or_eq_true_iff.mp h with hw | hc
  · have hpos : ∀ i ∈ Finset.range a, ∀ j ∈ Finset.range b, 0 ≤ w i j := of_decide_eq_true hw
    intro t hts _
    apply Finset.sum_nonneg
    intro z hz
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp (hts hz)
    exact_mod_cast hpos z.1 hi z.2 hj
  · exact upperMass_rat_of_check hc

/-- One reference pair, checked simultaneously in every active gap degree. -/
def checkRef (g : ℕ) (us vs : Array ℕ) : Bool :=
  (List.range (3*g-1)).all (fun k =>
    certGrid (g+1) (g+1) (signedGap g (k+2) us vs))

theorem upperMass_of_checkRef {g d : ℕ} {us vs : Array ℕ} (hd : 2 ≤ d) (hdeg : d ≤ 3*g)
    (h : checkRef g us vs = true) :
    UpperMass (Finset.range (g+1) ×ˢ Finset.range (g+1))
      (fun z => (signedGap g d us vs z.1 z.2 : ℚ)) := by
  have hk : d-2 ∈ List.range (3*g-1) := List.mem_range.mpr (by omega)
  have hs := List.all_eq_true.mp h (d-2) hk
  rw [Nat.sub_add_cancel hd] at hs
  exact upperMass_of_certGrid hs

/-- Full likelihood transport from a checked integer reference. -/
theorem upperMass_of_reference {g d : ℕ} {us vs : Array ℕ} {U V : ℕ → ℚ}
    (hd : 2 ≤ d) (hdeg : d ≤ 3*g) (h : checkRef g us vs = true)
    (hu : ∀ i ∈ Finset.range (g+1), 0 < (weight us i : ℚ))
    (hv : ∀ j ∈ Finset.range (g+1), 0 < (weight vs j : ℚ))
    (hU : ∀ i ∈ Finset.range (g+1), 0 ≤ U i)
    (hV : ∀ j ∈ Finset.range (g+1), 0 ≤ V j)
    (hxu : MonotoneOn (fun i => U i / (weight us i : ℚ)) (↑(Finset.range (g+1)) : Set ℕ))
    (hxv : MonotoneOn (fun j => V j / (weight vs j : ℚ)) (↑(Finset.range (g+1)) : Set ℕ)) :
    UpperMass (Finset.range (g+1) ×ˢ Finset.range (g+1))
      (fun z => U z.1 * V z.2 * (gap g d z.1 z.2 : ℚ)) := by
  apply upperMass_product_reweight hu hv hU hV hxu hxv
  simpa only [signedGap, Int.cast_mul, Int.cast_natCast] using upperMass_of_checkRef hd hdeg h

/-- The N = 229 universal g = 2 reference marginals, with all five gap degrees checked. -/
theorem checkRef_two : checkRef 2 #[13225,26220,12882] #[3505683,1405300,137150] = true := by
  decide +kernel

end MO121687.TopBox

end

section


/-! Likelihood comparison of finite hypergeometric marginals with reference weights. -/

namespace MO121687.TopBox
open MO121687.TopOrder
open scoped BigOperators

/-- Unnormalized mass for g draws without replacement, with s of n successes. -/
def hyp (n s g i : ℕ) : ℕ := s.choose i * (n-s).choose (g-i)

/-- The adjacent hypergeometric recurrence, restricted to the positive lower
support, has no truncated-subtraction boundary term. -/
theorem hyp_succ {n s g i : ℕ} (hi : i < g) (hsupp : g-i ≤ n-s) :
    hyp n s g (i+1) * ((i+1)*(n-s-(g-i)+1)) =
      hyp n s g i * ((s-i)*(g-i)) := by
  have hc : (n-s).choose (g-(i+1)) * (n-s-(g-i)+1) =
      (n-s).choose (g-i) * (g-i) := by
    have ht := (Nat.choose_succ_right_eq (n-s) (g-(i+1))).symm
    rwa [show g-(i+1)+1 = g-i by omega,
      show n-s-(g-(i+1)) = n-s-(g-i)+1 by omega] at ht
  unfold hyp
  calc
    _ = (s.choose (i+1) * (i+1)) * ((n-s).choose (g-(i+1)) * (n-s-(g-i)+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq, hc]; ring

/-- Adjacent reference cross-products imply monotonicity even when the
hypergeometric weights vanish on an initial part of the reference support. -/
theorem monotone_hyp_ratio {n s g : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i ≤ g, 0 < r i)
    (hc : ∀ i < g, g-i ≤ n-s →
      r (i+1) * ((i+1)*(n-s-(g-i)+1)) ≤ r i * ((s-i)*(g-i))) :
    MonotoneOn (fun i => (hyp n s g i : ℚ) / (r i : ℚ)) (↑(Finset.range (g+1)) : Set ℕ) := by
  have setEq : (↑(Finset.range (g+1)) : Set ℕ) = Set.Icc 0 g := by ext x; simp [Nat.lt_succ_iff]
  rw [setEq]
  apply monotoneOn_ratio_Icc
  · intro i hi
    exact_mod_cast hr i hi.2
  · intro i _ hi
    by_cases hsup : g-i ≤ n-s
    · have hmul := Nat.mul_le_mul_left (hyp n s g i) (hc i hi hsup)
      have hre := hyp_succ (n := n) (s := s) hi hsup
      have hz : 0 < (i+1)*(n-s-(g-i)+1) := Nat.mul_pos (by omega) (by omega)
      have hh : hyp n s g i * r (i+1) * ((i+1)*(n-s-(g-i)+1)) ≤
          hyp n s g (i+1) * r i * ((i+1)*(n-s-(g-i)+1)) := by
        calc
          _ ≤ r i * (hyp n s g i * ((s-i)*(g-i))) := by
            simpa only [mul_comm, mul_left_comm, mul_assoc] using hmul
          _ = _ := by rw [← hre]; ring
      exact_mod_cast (Nat.le_of_mul_le_mul_right hh hz)
    · have hzero : hyp n s g i = 0 := by simp [hyp, Nat.choose_eq_zero_of_lt (by omega : n-s < g-i)]
      simp only [hzero, Nat.cast_zero, zero_mul]
      positivity

/-- At each grid edge, check a linear inequality at the minimum dimension N
and its asymptotic slope. The success proportion lower bound is K / m. -/
def RefOK (N m K g : ℕ) (r : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.range (g+1), 0 < r i) ∧
  ∀ i ∈ Finset.range g,
    let A := r (i+1)*(i+1)
    let B := r i*(g-i)
    A*m ≤ (A+B)*K ∧ (A*N+B*i)*m ≤ (A+B)*(K*N) + A*(g-i-1)*m

instance (N m K g : ℕ) (r : ℕ → ℕ) : Decidable (RefOK N m K g r) := by
  unfold RefOK
  infer_instance

/-- One finite edge test transports to every dimension n ≥ N and every
success fraction at least K/m, by affine interpolation of cross products. -/
theorem monotone_hyp_ratio_of_refOK {n s g N m K : ℕ} {r : ℕ → ℕ} (hm : 0 < m)
    (hN : N ≤ n) (hgs : g ≤ s) (hsn : s ≤ n) (hfrac : K*n ≤ m*s)
    (h : RefOK N m K g r) :
    MonotoneOn (fun i => (hyp n s g i : ℚ) / (r i : ℚ)) (↑(Finset.range (g+1)) : Set ℕ) := by
  apply monotone_hyp_ratio (fun i hi => h.1 i (Finset.mem_range.mpr (by omega)))
  intro i hi hsup
  let A := r (i+1)*(i+1)
  let B := r i*(g-i)
  obtain ⟨hsl,hbase⟩ := h.2 i (Finset.mem_range.mpr hi)
  change A*m ≤ (A+B)*K at hsl
  change (A*N+B*i)*m ≤ (A+B)*(K*N) + A*(g-i-1)*m at hbase
  have hdiff := Nat.mul_le_mul_right (n-N) hsl
  have hbound : (A*n+B*i)*m ≤ (A+B)*(K*n) + A*(g-i-1)*m := by
    have he : n = N+(n-N) := by omega
    calc
      _ = (A*N+B*i)*m + (A*m)*(n-N) := by
        conv_lhs => rw [he]
        ring
      _ ≤ ((A+B)*(K*N)+A*(g-i-1)*m) + ((A+B)*K)*(n-N) := Nat.add_le_add hbase hdiff
      _ = _ := by
        conv_rhs => rw [he]
        ring
  have hf := Nat.mul_le_mul_left (A+B) hfrac
  have hsmall : (A*n+B*i)*m ≤ ((A+B)*s+A*(g-i-1))*m := by
    exact hbound.trans (by nlinarith only [hf])
  have hedge := Nat.le_of_mul_le_mul_right hsmall hm
  have hnEq : (n-s-(g-i)+1) + s + (g-i-1) = n := by omega
  have hsEq : (s-i)+i=s := by omega
  have hA := congrArg (A * ·) hnEq
  have hB := congrArg (B * ·) hsEq
  have hd : A*(n-s-(g-i)+1) ≤ B*(s-i) := by nlinarith only [hA,hB,hedge]
  simpa only [A, B, mul_comm, mul_left_comm, mul_assoc] using hd

/-- From three executable checks to all actual middle-density subset pairs in
all n ≥ 229. The verified grid is the integer-scaled direct gain. -/
theorem middle_hyper_upper {n s g d : ℕ} {us vs : Array ℕ}
    (hn : 229 ≤ n) (hs : s ≤ n-1) (hmid : n ≤ 2*s+1)
    (hdense : 34*(s-1) < 31*(n-1)) (hg : g ≤ 39)
    (hd : 2 ≤ d) (hdeg : d ≤ 3*g)
    (hu : RefOK 229 229 114 g (weight us))
    (hv : RefOK 229 3893 650 g (weight vs))
    (href : checkRef g us vs = true) :
    UpperMass (Finset.range (g+1) ×ˢ Finset.range (g+1))
      (fun z => (hyp n s g z.1 : ℚ) * (hyp n (2*n-2-2*s) g z.2 : ℚ) *
        (gap g d z.1 z.2 : ℚ)) := by
  refine upperMass_of_reference (U := fun i => (hyp n s g i : ℚ))
    (V := fun j => (hyp n (2*n-2-2*s) g j : ℚ)) hd hdeg href ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; exact_mod_cast hu.1 i hi
  · intro i hi; exact_mod_cast hv.1 i hi
  · intro i hi; positivity
  · intro j hj; positivity
  · exact monotone_hyp_ratio_of_refOK (by decide) hn (by omega) (by omega) (by omega) hu
  · exact monotone_hyp_ratio_of_refOK (by decide) hn (by omega) (by omega) (by omega) hv

/-- Exchange which subset is drawn first when two labeled subsets are disjoint. -/
theorem choose_disjoint (n a b : ℕ) :
    n.choose a * (n-a).choose b = n.choose b * (n-b).choose a := by
  have hl := Nat.choose_mul (n := n) (k := a+b) (s := a) (by omega)
  have hr := Nat.choose_mul (n := n) (k := a+b) (s := b) (by omega)
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right] at hl hr
  rw [← hl, ← hr, Nat.choose_symm_add]

/-- The two unnormalized conventions for the hypergeometric support differ
by a fixed factor independent of the observed count. -/
theorem hyp_normalization {n s g i : ℕ} (hs : s ≤ n) (hg : g ≤ n)
    (hi : i ≤ s) (hj : i ≤ g) :
    n.choose s * hyp n s g i =
      n.choose g * (g.choose i * (n-g).choose (s-i)) := by
  unfold hyp
  rw [←Nat.mul_assoc, Nat.choose_mul hi, ←Nat.mul_assoc (n.choose g), Nat.choose_mul hj]
  rw [Nat.mul_assoc, Nat.mul_assoc]
  congr 1
  have h := choose_disjoint (n-i) (s-i) (g-i)
  rwa [show n-i-(s-i)=n-s by omega, show n-i-(g-i)=n-g by omega] at h

/-- Integer counts used for small dimensions with both supports truncated. -/
def hypWeights (n s g : ℕ) : Array ℕ :=
  ((List.range (g+1)).map fun i => binom s i * binom (n-s) (g-i)).toArray

theorem weight_hypWeights {n s g i : ℕ} (hi : i ≤ g) :
    weight (hypWeights n s g) i = hyp n s g i := by
  simp [weight,hypWeights,hyp,binom_eq_choose, Nat.lt_succ_of_le hi]

/-- A single actual dimension can use its integer marginals directly, including
zeros at either end of the support. No ratio comparison is needed. -/
theorem actual_hyper_upper_of_check {n s b g d : ℕ} (hd : 2 ≤ d) (hdeg : d ≤ 3*g)
    (h : checkRef g (hypWeights n s g) (hypWeights n b g) = true) :
    UpperMass (Finset.range (g+1) ×ˢ Finset.range (g+1))
      (fun z => (hyp n s g z.1 : ℚ) * (hyp n b g z.2 : ℚ) * (gap g d z.1 z.2 : ℚ)) := by
  intro t hts ht
  have h0 := upperMass_of_checkRef hd hdeg h t hts ht
  refine h0.trans_eq (Finset.sum_congr rfl ?_)
  intro z hz
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp (hts hz)
  rw [Finset.mem_range_succ_iff] at hx hy
  simp only [signedGap,Int.cast_mul,Int.cast_natCast,weight_hypWeights hx,weight_hypWeights hy]

end MO121687.TopBox

end

section


namespace MO121687.TopBox
open MO121687.TopOrder MO121687.TopHinge MO121687.Full
open Finset

/-- Recover the conditional top-gap gain from its denominator-cleared integer. -/
theorem gap_scale {g d u v : ℕ} (hg : 0 < g) (hu : u ≤ g) (hv : v ≤ g) :
    (gap g d u v : ℚ) = (g : ℚ)^(d+2) * localGap g (2*u+v) d 0 u v := by
  have hgz : (g : ℚ) ≠ 0 := by positivity
  have hmiss : misses g = ((g : ℚ)-1)/g := by
    unfold misses hit
    field_simp [hgz]
  unfold gap localGap MO121687.TopHinge.gain
  rw [hmiss]
  simp only [binom_eq_choose, Int.cast_sub,Int.cast_natCast,Nat.cast_mul,Nat.cast_add,
    Nat.cast_pow,Nat.cast_sub (show 1 ≤ g by omega),Nat.cast_sub hu,Nat.cast_sub hv,Nat.cast_one]
  simp [Fintype.sum_prod_type,slots,fourMass,bernMass,div_pow,pow_add]
  field_simp [hgz]
  <;> ring

private theorem hyp_zero_outside {n s g u : ℕ} (hs : s ≤ n) (hg : g ≤ n)
    (hu : u ≤ g) (hn : ¬(u ≤ s ∧ s-u ≤ n-g)) : hyp n s g u = 0 := by
  by_cases h : u ≤ s
  · have hlt : n-s < g-u := by omega
    simp [hyp,Nat.choose_eq_zero_of_lt hlt]
  · simp [hyp,Nat.choose_eq_zero_of_lt (by omega : s < u)]

private theorem grid_within {n s b g : ℕ} :
    grid (n-g) g s b ⊆ range (g+1) ×ˢ range (g+1) := by
  intro z hz
  obtain ⟨⟨_,hu,_⟩,⟨_,hv,_⟩⟩ := mem_grid.mp hz
  exact mem_product.mpr ⟨mem_range_succ_iff.mpr hu,mem_range_succ_iff.mpr hv⟩

theorem qZero_cert_of_hyper {n s b g : ℕ} (hs : s ≤ n) (hb : b ≤ n)
    (hg0 : 0 < g) (hg : g ≤ n)
    (hraw : ∀ d, 2 ≤ d → d ≤ 3*g →
      UpperMass (range (g+1) ×ˢ range (g+1)) (fun z =>
        (hyp n s g z.1 : ℚ)*(hyp n b g z.2 : ℚ)*(gap g d z.1 z.2 : ℚ))) :
    ComponentCertificate (n-g) g 0 s b := by
  intro d _
  by_cases hd : d < 2
  · intro t hts _
    apply sum_nonneg
    intro z hz
    rcases d with _ | d
    · simp [localGap_zero]
    · have : d = 0 := by omega
      subst d
      rw [totalSlots,localGap_one g 0 z.1 z.2 hg0,mul_zero]
  by_cases hdeg : d ≤ 3*g
  · have hsub := upperMass_support (hraw d (by omega) hdeg) (grid_within (n:=n) (s:=s) (b:=b))
      (by
        intro z hz hn
        obtain ⟨hi,hj⟩ := mem_product.mp hz
        rw [mem_range_succ_iff] at hi hj
        by_cases hx : z.1 ≤ s ∧ s-z.1 ≤ n-g
        · have hy : ¬(z.2 ≤ b ∧ b-z.2 ≤ n-g) := by
            intro hy
            exact hn (mem_grid.mpr ⟨⟨hx.1,hi,hx.2⟩,⟨hy.1,hj,hy.2⟩⟩)
          simp [hyp_zero_outside hb hg hj hy]
        · simp [hyp_zero_outside hs hg hi hx])
    let c : ℚ := (n.choose s : ℚ)*n.choose b /
      ((n.choose g : ℚ)^2*(g : ℚ)^(d+2))
    have hc : 0 ≤ c := by dsimp [c]; positivity
    intro t hts ht
    have hsum := mul_nonneg hc (hsub t hts ht)
    rw [mul_sum] at hsum
    refine hsum.trans_eq (sum_congr rfl ?_)
    intro z hz
    obtain ⟨⟨hus,hug,_⟩,⟨hvb,hvg,_⟩⟩ := mem_grid.mp (hts hz)
    have hpos : (n.choose g : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hg).ne'
    have hgz : (g : ℚ) ≠ 0 := by positivity
    have h₁ : (n.choose s : ℚ)*(hyp n s g z.1 : ℚ) =
        (n.choose g : ℚ)*((g.choose z.1 : ℚ)*(n-g).choose (s-z.1)) := by
      exact_mod_cast hyp_normalization hs hg hus hug
    have h₂ : (n.choose b : ℚ)*(hyp n b g z.2 : ℚ) =
        (n.choose g : ℚ)*((g.choose z.2 : ℚ)*(n-g).choose (b-z.2)) := by
      exact_mod_cast hyp_normalization hb hg hvb hvg
    rw [gap_scale hg0 hug hvg]
    simp only [c,totalSlots,zero_mul,zero_add,gridWeight,layerWeight]
    field_simp [hpos,hgz]
    linear_combination (localGap g (2*z.1+z.2) d 0 z.1 z.2)*(n.choose b : ℚ)*(hyp n b g z.2 : ℚ) * h₁ +
      (localGap g (2*z.1+z.2) d 0 z.1 z.2)*(n.choose g : ℚ)*(g.choose z.1 : ℚ)*((n-g).choose (s-z.1) : ℚ) * h₂
  · intro t ht _
    apply sum_nonneg
    intro z hz
    obtain ⟨⟨_,hu,_⟩,⟨_,hv,_⟩⟩ := mem_grid.mp (ht hz)
    have hlt : 2*z.1+z.2 < d := by omega
    unfold localGap MO121687.TopHinge.gain
    simp only [totalSlots,zero_mul,zero_add,Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,
      zero_mul,zero_sub]
    have hzero (j : Bool × Bool) : (2*z.1+z.2-slots 0 j).choose d = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    simp [hzero]

end MO121687.TopBox

end

section


namespace MO121687.CertifiedChoose

/-- A small factorial cache; every entry is kernel verified below. -/
private def table : Array ℕ := #[
  1,
  1,
  2,
  6,
  24,
  120,
  720,
  5040,
  40320,
  362880,
  3628800,
  39916800,
  479001600,
  6227020800,
  87178291200,
  1307674368000,
  20922789888000,
  355687428096000,
  6402373705728000,
  121645100408832000,
  2432902008176640000,
  51090942171709440000,
  1124000727777607680000,
  25852016738884976640000,
  620448401733239439360000,
  15511210043330985984000000,
  403291461126605635584000000,
  10888869450418352160768000000,
  304888344611713860501504000000,
  8841761993739701954543616000000,
  265252859812191058636308480000000,
  8222838654177922817725562880000000,
  263130836933693530167218012160000000,
  8683317618811886495518194401280000000,
  295232799039604140847618609643520000000,
  10333147966386144929666651337523200000000,
  371993326789901217467999448150835200000000,
  13763753091226345046315979581580902400000000,
  523022617466601111760007224100074291200000000,
  20397882081197443358640281739902897356800000000,
  815915283247897734345611269596115894272000000000,
  33452526613163807108170062053440751665152000000000,
  1405006117752879898543142606244511569936384000000000,
  60415263063373835637355132068513997507264512000000000,
  2658271574788448768043625811014615890319638528000000000,
  119622220865480194561963161495657715064383733760000000000,
  5502622159812088949850305428800254892961651752960000000000,
  258623241511168180642964355153611979969197632389120000000000,
  12413915592536072670862289047373375038521486354677760000000000,
  608281864034267560872252163321295376887552831379210240000000000,
  30414093201713378043612608166064768844377641568960512000000000000,
  1551118753287382280224243016469303211063259720016986112000000000000,
  80658175170943878571660636856403766975289505440883277824000000000000,
  4274883284060025564298013753389399649690343788366813724672000000000000,
  230843697339241380472092742683027581083278564571807941132288000000000000,
  12696403353658275925965100847566516959580321051449436762275840000000000000,
  710998587804863451854045647463724949736497978881168458687447040000000000000,
  40526919504877216755680601905432322134980384796226602145184481280000000000000,
  2350561331282878571829474910515074683828862318181142924420699914240000000000000,
  138683118545689835737939019720389406345902876772687432540821294940160000000000000,
  8320987112741390144276341183223364380754172606361245952449277696409600000000000000,
  507580213877224798800856812176625227226004528988036003099405939480985600000000000000,
  31469973260387937525653122354950764088012280797258232192163168247821107200000000000000,
  1982608315404440064116146708361898137544773690227268628106279599612729753600000000000000,
  126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000,
  8247650592082470666723170306785496252186258551345437492922123134388955774976000000000000000,
  544344939077443064003729240247842752644293064388798874532860126869671081148416000000000000000,
  36471110918188685288249859096605464427167635314049524593701628500267962436943872000000000000000,
  2480035542436830599600990418569171581047399201355367672371710738018221445712183296000000000000000,
  171122452428141311372468338881272839092270544893520369393648040923257279754140647424000000000000000,
  11978571669969891796072783721689098736458938142546425857555362864628009582789845319680000000000000000,
  850478588567862317521167644239926010288584608120796235886430763388588680378079017697280000000000000000,
  61234458376886086861524070385274672740778091784697328983823014963978384987221689274204160000000000000000,
  4470115461512684340891257138125051110076800700282905015819080092370422104067183317016903680000000000000000,
  330788544151938641225953028221253782145683251820934971170611926835411235700971565459250872320000000000000000,
  24809140811395398091946477116594033660926243886570122837795894512655842677572867409443815424000000000000000000,
  1885494701666050254987932260861146558230394535379329335672487982961844043495537923117729972224000000000000000000,
  145183092028285869634070784086308284983740379224208358846781574688061991349156420080065207861248000000000000000000,
  11324281178206297831457521158732046228731749579488251990048962825668835325234200766245086213177344000000000000000000,
  894618213078297528685144171539831652069808216779571907213868063227837990693501860533361810841010176000000000000000000,
  71569457046263802294811533723186532165584657342365752577109445058227039255480148842668944867280814080000000000000000000,
  5797126020747367985879734231578109105412357244731625958745865049716390179693892056256184534249745940480000000000000000000,
  475364333701284174842138206989404946643813294067993328617160934076743994734899148613007131808479167119360000000000000000000,
  39455239697206586511897471180120610571436503407643446275224357528369751562996629334879591940103770870906880000000000000000000,
  3314240134565353266999387579130131288000666286242049487118846032383059131291716864129885722968716753156177920000000000000000000,
  281710411438055027694947944226061159480056634330574206405101912752560026159795933451040286452340924018275123200000000000000000000,
  24227095383672732381765523203441259715284870552429381750838764496720162249742450276789464634901319465571660595200000000000000000000,
  2107757298379527717213600518699389595229783738061356212322972511214654115727593174080683423236414793504734471782400000000000000000000,
  185482642257398439114796845645546284380220968949399346684421580986889562184028199319100141244804501828416633516851200000000000000000000,
  16507955160908461081216919262453619309839666236496541854913520707833171034378509739399912570787600662729080382999756800000000000000000000,
  1485715964481761497309522733620825737885569961284688766942216863704985393094065876545992131370884059645617234469978112000000000000000000000,
  135200152767840296255166568759495142147586866476906677791741734597153670771559994765685283954750449427751168336768008192000000000000000000000,
  12438414054641307255475324325873553077577991715875414356840239582938137710983519518443046123837041347353107486982656753664000000000000000000000,
  1156772507081641574759205162306240436214753229576413535186142281213246807121467315215203289516844845303838996289387078090752000000000000000000000,
  108736615665674308027365285256786601004186803580182872307497374434045199869417927630229109214583415458560865651202385340530688000000000000000000000,
  10329978488239059262599702099394727095397746340117372869212250571234293987594703124871765375385424468563282236864226607350415360000000000000000000000,
  991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000000,
  96192759682482119853328425949563698712343813919172976158104477319333745612481875498805879175589072651261284189679678167647067832320000000000000000000000,
  9426890448883247745626185743057242473809693764078951663494238777294707070023223798882976159207729119823605850588608460429412647567360000000000000000000000,
  933262154439441526816992388562667004907159682643816214685929638952175999932299156089414639761565182862536979208272237582511852109168640000000000000000000000,
  93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000,
  9425947759838359420851623124482936749562312794702543768327889353416977599316221476503087861591808346911623490003549599583369706302603264000000000000000000000000,
  961446671503512660926865558697259548455355905059659464369444714048531715130254590603314961882364451384985595980362059157503710042865532928000000000000000000000000,
  99029007164861804075467152545817733490901658221144924830052805546998766658416222832141441073883538492653516385977292093222882134415149891584000000000000000000000000,
  10299016745145627623848583864765044283053772454999072182325491776887871732475287174542709871683888003235965704141638377695179741979175588724736000000000000000000000000,
  1081396758240290900504101305800329649720646107774902579144176636573226531909905153326984536526808240339776398934872029657993872907813436816097280000000000000000000000000,
  114628056373470835453434738414834942870388487424139673389282723476762012382449946252660360871841673476016298287096435143747350528228224302506311680000000000000000000000000,
  12265202031961379393517517010387338887131568154382945052653251412013535324922144249034658613287059061933743916719318560380966506520420000368175349760000000000000000000000000,
  1324641819451828974499891837121832599810209360673358065686551152497461815091591578895743130235002378688844343005686404521144382704205360039762937774080000000000000000000000000,
  144385958320249358220488210246279753379312820313396029159834075622223337844983482099636001195615259277084033387619818092804737714758384244334160217374720000000000000000000000000,
  15882455415227429404253703127090772871724410234473563207581748318444567162948183030959960131517678520479243672638179990208521148623422266876757623911219200000000000000000000000000,
  1762952551090244663872161047107075788761409536026565516041574063347346955087248316436555574598462315773196047662837978913145847497199871623320096254145331200000000000000000000000000,
  197450685722107402353682037275992488341277868034975337796656295094902858969771811440894224355027779366597957338237853638272334919686385621811850780464277094400000000000000000000000000,
  22311927486598136465966070212187151182564399087952213171022161345724023063584214692821047352118139068425569179220877461124773845924561575264739138192463311667200000000000000000000000000,
  2543559733472187557120132004189335234812341496026552301496526393412538629248600474981599398141467853800514886431180030568224218435400019580180261753940817530060800000000000000000000000000,
  292509369349301569068815180481773552003419272043053514672100535242441942363589054622883930786268803187059211939585703515345785120071002251720730101703194015956992000000000000000000000000000,
  33931086844518982011982560935885732032396635556994207701963662088123265314176330336254535971207181169698868584991941607780111073928236261199604691797570505851011072000000000000000000000000000,
  3969937160808720895401959629498630647790406360168322301129748464310422041758630649341780708631240196854767624444057168110272995649603642560353748940315749184568295424000000000000000000000000000,
  468452584975429065657431236280838416439267950499862031533310318788629800927518416622330123618486343228862579684398745837012213486653229822121742374957258403779058860032000000000000000000000000000,
  55745857612076058813234317117419771556272886109483581752463927935846946310374691578057284710599874844234646982443450754604453404911734348832487342619913750049708004343808000000000000000000000000000,
  6689502913449127057588118054090372586752746333138029810295671352301633557244962989366874165271984981308157637893214090552534408589408121859898481114389650005964960521256960000000000000000000000000000,
  809429852527344373968162284544935082997082306309701607045776233628497660426640521713391773997910182738287074185078904956856663439318382745047716214841147650721760223072092160000000000000000000000000000,
  98750442008336013624115798714482080125644041369783596059584700502676714572050143649033796427745042294071023050579626404736512939596842694895821378210620013388054747214795243520000000000000000000000000000,
  12146304367025329675766243241881295855454217088483382315328918161829235892362167668831156960612640202170735835221294047782591091570411651472186029519906261646730733907419814952960000000000000000000000000000,
  1506141741511140879795014161993280686076322918971939407100785852066825250652908790935063463115967385069171243567440461925041295354731044782551067660468376444194611004520057054167040000000000000000000000000000,
  188267717688892609974376770249160085759540364871492425887598231508353156331613598866882932889495923133646405445930057740630161919341380597818883457558547055524326375565007131770880000000000000000000000000000000,
  23721732428800468856771473051394170805702085973808045661837377170052497697783313457227249544076486314839447086187187275319400401837013955325179315652376928996065123321190898603130880000000000000000000000000000000,
  3012660018457659544809977077527059692324164918673621799053346900596667207618480809067860692097713761984609779945772783965563851033300772326297773087851869982500270661791244122597621760000000000000000000000000000000,
  385620482362580421735677065923463640617493109590223590278828403276373402575165543560686168588507361534030051833058916347592172932262498857766114955245039357760034644709279247692495585280000000000000000000000000000000,
  49745042224772874403902341504126809639656611137138843145968864022652168932196355119328515747917449637889876686464600208839390308261862352651828829226610077151044469167497022952331930501120000000000000000000000000000000,
  6466855489220473672507304395536485253155359447828049608975952322944781961185526165512707047229268452925683969240398027149120740074042105844737747799459310029635780991774612983803150965145600000000000000000000000000000000,
  847158069087882051098456875815279568163352087665474498775849754305766436915303927682164623187034167333264599970492141556534816949699515865660644961729169613882287309922474300878212776434073600000000000000000000000000000000,
  111824865119600430744996307607616902997562475571842633838412167568361169672820118454045730260688510087990927196104962685462595837360336094267205134948250389032461924909766607715924086489297715200000000000000000000000000000000,
  14872707060906857289084508911813048098675809251055070300508818286592035566485075754388082124671571841702793317081960037166525246368924700537538282948117301741317436012998958826217903503076596121600000000000000000000000000000000,
  1992942746161518876737324194182948445222558439641379420268181650403332765909000151088003004705990626788174304488982644980314383013435909872030129915047718433336536425741860482713199069412263880294400000000000000000000000000000000,
  269047270731805048359538766214698040105045389351586221736204522804449923397715020396880405635308734616403531106012657072342441706813847832724067538531441988500432417475151165166281874370655623839744000000000000000000000000000000000,
  36590428819525486576897272205198933454286172951815726156123815101405189582089242773975735166401987907830880230417721361838572072126683305250473185240276110436058808776620558462614334914409164842205184000000000000000000000000000000000,
  5012888748274991661034926292112253883237205694398754483388962668892510972746226260034675717797072343372830591567227826571884373881355612819314826377917827129740056802397016509378163883274055583382110208000000000000000000000000000000000,
  691778647261948849222819828311491035886734385827028118707676848307166514238979223884785249055995983385450621636277440066920043595627074569065446040152660143904127838730788278294186615891819670506731208704000000000000000000000000000000000,
  96157231969410890041971956135297253988256079629956908500367081914696145479218112119985149618783441690577636407442564169301886059792163365100096999581219760002673769583579570682891939608962934200435638009856000000000000000000000000000000000,
  13462012475717524605876073858941615558355851148193967190051391468057460367090535696797920946629681836680869097041958983702264048370902871114013579941370766400374327741701139895604871545254810788060989321379840000000000000000000000000000000000,
  1898143759076170969428526414110767793728175011895349373797246196996101911759765533248506853474785138972002542682916216702019230820297304827075914771733278062452780211579860725280286887880928321116599494314557440000000000000000000000000000000000,
  269536413788816277658850750803729026709400851689139611079208959973446471469886705721287973193419489734024361060974102771686730776482217285444779897586125484868294790044340222989800738079091821598557128192667156480000000000000000000000000000000000,
  38543707171800727705215657364933250819444321791546964384326881276202845420193798918144180166658987031965483631719296696351202501036957071818603525354815944336166154976340651887541505545310130488593669331551403376640000000000000000000000000000000000,
  5550293832739304789551054660550388117999982337982762871343070903773209740507907044212761943998894132603029642967578724274573160149321818341878907651093495984407926316593053871805976798524658790357488383743402086236160000000000000000000000000000000000,
  804792605747199194484902925779806277109997439007500616344745281047115412373646521410850481879839649227439298230298915019813108221651663659572441609408556917739149315905992811411866635786075524601835815642793302504243200000000000000000000000000000000000,
  117499720439091082394795827163851716458059626095095089986332811032878850206552392125984170354456588787206137541623641592892713800361142894297576474973649309989915800122274950466132528824767026591868029083847822165619507200000000000000000000000000000000000,
  17272458904546389112034986593086202319334765035978978227990923221833190980363201642519673042105118551719302218618675314155228928653088005461743741821126448568517622617974417718521481737240752909004600275325629858346067558400000000000000000000000000000000000,
  2556323917872865588581178015776757943261545225324888777742656636831312265093753843092911610231557545654456728355563946494973881440657024808338073789526714388140608147460213822341179297111631430532680840748193219035217998643200000000000000000000000000000000000,
  380892263763056972698595524350736933545970238573408427883655838887865527498969322620843829924502074302514052524979028027751108334657896696442372994639480443832950613971571859528835715269633083149369445271480789636247481797836800000000000000000000000000000000000,
  57133839564458545904789328652610540031895535786011264182548375833179829124845398393126574488675311145377107878746854204162666250198684504466355949195922066574942592095735778929325357290444962472405416790722118445437122269675520000000000000000000000000000000000000,
  8627209774233240431623188626544191544816225903687700891564804750810154197851655157362112747789971982951943289690774984828562603780001360174419748328584232052816331406456102618328128950857189333333217935399039885261005462721003520000000000000000000000000000000000000,
  1311335885683452545606724671234717114812066337360530535517850322123143438073451583919041137664075741408695380032997797693941515774560206746511801745944803272028082373781327597985875600530292778666649126180654062559672830333592535040000000000000000000000000000000000000,
  200634390509568239477828874698911718566246149616161171934231099284840946025238092339613294062603588435530393145048663047173051913507711632216305667129554900620296603188543122491838966881134795135997316305640071571629943041039657861120000000000000000000000000000000000000,
  30897696138473508879585646703632404659201907040888820477871589289865505687886666220300447285640952619071680544337494109264649994680187591361311072737951454695525676891035640863743200899694758450943586711068571022031011228320107310612480000000000000000000000000000000000000,
  4789142901463393876335775239063022722176295591337767174070096339929153381622433264146569329274347655956110484372311586936020749175429076661003216274382475477806479918110524333880196139452687559896255940215628508414806740389616633144934400000000000000000000000000000000000000,
  747106292628289444708380937293831544659502112248691679154935029028947927533099589206864815366798234329153235562080607562019236871366935959116501738803666174537810867225241796085310597754619259343815926673638047312709851500780194770609766400000000000000000000000000000000000000,
  117295687942641442819215807155131552511541831623044593627324799557544824622696635505477776012587322789677057983246655387237020188804608945581290772992175589402436306154362961985393763847475223716979100487761173428095446685622490578985733324800000000000000000000000000000000000000,
  18532718694937347965436097530510785296823609396441045793117318330092082290386068409865488609988797000768975161352971551183449189831128213401843942132763743125584936372389347993692214687901085347282697877066265401639080576328353511479745865318400000000000000000000000000000000000000,
  2946702272495038326504339507351214862194953894034126281105653614484641084171384877168612688988218723122267050655122476638168421183149385930893186799109435156968004883209906330997062135376272570217948962453536198860613811636208208325279592585625600000000000000000000000000000000000000,
  471472363599206132240694321176194377951192623045460204976904578317542573467421580346978030238114995699562728104819596262106947389303901748942909887857509625114880781313585012959529941660203611234871833992565791817698209861793313332044734813700096000000000000000000000000000000000000000,
  75907050539472187290751785709367294850142012310319093001281637109124354328254874435863462868336514307629599224875954998199218529677928181579808491945059049643495805791487187086484320607292781408814365272803092482649411787748723446459202305005715456000000000000000000000000000000000000000,
  12296942187394494341101789284917501765723005994271693066207625211678145401177289658609880984670515317835995074429904709708273401807824365415928975695099566042246320538220924308010459938381430588227927174194100982189204709615293198326390773410925903872000000000000000000000000000000000000000,
  2004401576545302577599591653441552787812849977066285969791842909503537700391898214353410600501293996807267197132074467682448564494675371562796423038301229264886150247730010662205704969956173185881152129393638460096840367667292791327201696065980922331136000000000000000000000000000000000000000,
  328721858553429622726333031164414657201307396238870899045862237158580182864271307153959338482212215476391820329660212699921564577126760936298613378281401599441328640627721748601735615072812402484508949220556707455881820297436017777661078154820871262306304000000000000000000000000000000000000000,
  54239106661315887749844950142128418438215720379413698342567269131165730172604765680403290849565015553604650354393935095487058155225915554489271207416431263907819225703574088519286376487014046409943976621391856730220500349076942933314077895545443758280540160000000000000000000000000000000000000000,
  9003691705778437366474261723593317460743809582982673924866166675773511208652391102946946281027792581898371958829393225850851653767501982045219020431127589808697991466793298694201538496844331704050700119151048217216603057946772526930136930660543663874569666560000000000000000000000000000000000000000,
  1503616514864999040201201707840084015944216200358106545452649834854176371844949314192140028931641361177028117124508668717092226179172831001551576411998307498052564574954480881931656928973003394576466919898225052275172710677111011997332867420310791867053134315520000000000000000000000000000000000000000,
  252607574497319838753801886917134114678628321660161899636045172255501630469951484784279524860515748677740723676917456344471493998101035608260664837215715659672830848592352788164518364067464570288846442542901808782229015393754650015551921726612213033664926565007360000000000000000000000000000000000000000,
  42690680090047052749392518888995665380688186360567361038491634111179775549421800928543239701427161526538182301399050122215682485679075017796052357489455946484708413412107621199803603527401512378815048789750405684196703601544535852628274771797464002689372589486243840000000000000000000000000000000000000000,
  7257415615307998967396728211129263114716991681296451376543577798900561843401706157852350749242617459511490991237838520776666022565442753025328900773207510902400430280058295603966612599658257104398558294257568966313439612262571094946806711205568880457193340212661452800000000000000000000000000000000000000000,
  1241018070217667823424840524103103992616605577501693185388951803611996075221691752992751978120487585576464959501670387052809889858690710767331242032218484364310473577889968548278290754541561964852153468318044293239598173696899657235903947616152278558180061176365108428800000000000000000000000000000000000000000,
  213455108077438865629072570145733886730056159330291227886899710221263324938130981514753340236723864719151973034287306573083301055694802251980973629541579310661401455397074590303866009781148657954570396550703618437210885875866741044575478989978191912006970522334798649753600000000000000000000000000000000000000000,
  36927733697396923753829554635211962404299715564140382424433649868278555214296659802052327860953228596413291334931704037143411082635200789592708437910693220744422451783693904122568819692138717826140678603271725989637483256524946200711557865266227200777205900363920166407372800000000000000000000000000000000000000000,
  6425425663347064733166342506526881458348150508160426541851455077080468607287618805557105047805861775775912692278116502462953528378524937389131268196460620409529506610362739317326974626432136901748478076969280322196922086635340638923811068556323532935233826663322108954882867200000000000000000000000000000000000000000,
  1124449491085736328304109938642204255210926338928074644824004638489082006275333290972493383366025810760784721148670387931016867466241864043097971934380608571667663656813479380532220559625623957805983663469624056384461365161184611811666936997356618263665919666081369067104501760000000000000000000000000000000000000000000,
  197903110431089593781523349201027948917123035651341137489024816374078433104458659211158835472420542693898110922165988275858968674058568071585243060450987108613508803599172370973670818494109816573853124770653833923665200268368491678853380911534764814405201861230320955810392309760000000000000000000000000000000000000000000,
  35028850546302858099329632808581946958330777310287381335557392498211882659489182680375113878618436056819965633223379924827037455308366548670588021699824718224591058237053509662339734873457437533572003084405728604488740447501223027157048421341653372149720729437766809178439438827520000000000000000000000000000000000000000000,
  6235135397241908741680674639927586558582878361231153877729215864681715113389074517106770270394081618113953882713761626619212667044889245663364667862568799843977208366195524719896472807475423880975816549024219691598995799655217698833954618998814300242650289839922492033762220111298560000000000000000000000000000000000000000000,
  1116089236106301664760840760547037993986335226660376544113529639778027005296644338562111878400540609642397745005763331164839067401035174973742275547399815172071920297548998924861468632538100874694671162275335324796220248138283968091277876800787759743434401881346126074043437399922442240000000000000000000000000000000000000000000,
  200896062499134299656951336898466838917540340798867777940435335160044860953395980941180138112097309735631594101037399609671032132186331495273609598531966730972945653558819806475064353856858157445040809209560358463319644664891114256430017824141796753818192338642302693327818731986039603200000000000000000000000000000000000000000000,
  36362187312343308237908191978622497844074801684595067807218795663968119832564672550353604998289613062149318532287769329350456815925726000644523337334285978306103163294146384971986648048091326497552386466930424881860855684345291680413833226169665212441092813294256787492335190489473168179200000000000000000000000000000000000000000000,
  6617918090846482099299290940109294607621613906596302340913820810842197809526770404164356109688709577311175972876374017941783140498482132117303247394840048051710775719534642064901569944752621422554534336981337328498675734550843085835317647162879068664278892019554735323605004669084116608614400000000000000000000000000000000000000000000,
  1211079010624906224171770242040000913194755344907123328387229208384122199143398983962077168073033852647945203036376445283346314711222230177466494273255728793463071956674839497876987299889729720327479783667584731115257659422804284707863129430806869565563037239578516564219715854442393339376435200000000000000000000000000000000000000000000,
  222838537954982745247605724535360168027834983462910692423250174342678484642385413049022198925438228887221917358693265932135721906864890352653834946279054097997205240028170467609365663179710268540256280194835590525207409333795988386246815815268464000063598852082447047816427717217400374445264076800000000000000000000000000000000000000000000,
  41225129521671807870807059039041631085149471940638478098301282253395519658841301414069106801206072344136054711358254197445108552770004715240959465061625008129482969405211536507732647688246399679947411836044584247163370726752257851455660925824665840011765787635252703846039127685219069272373854208000000000000000000000000000000000000000000000,
  7667874091030956263970112981261743381837801780958756926284038499131566656544482063016853865024329456009306176312635280724790190815220877034818460501462251512083832309369345790438272470013830340470218601504292669972386955175919960370752932203387846242188436500157002915363277749450746884661536882688000000000000000000000000000000000000000000000,
  1433892455022788821362411127495946012403668933039287545215115199337602964773818145784151672759549608273740254970462797495535765682446304005511052113773441032759676641852067662811956951892586273667930878481302729284836360617897032589330798322033527247289237625529359545172932939147289667431707397062656000000000000000000000000000000000000000000000,
  269571781544284298416133291969237850331889759411386058500441657475469357377477811407420514478795326355463167934447005929160723948299905153036077797389406914158819208668188720608647906955806219449571005154484913105549235796164642126794190084542303122490376673599519594492511392559690457477160990647779328000000000000000000000000000000000000000000000,
  50949066711869732400649192182185953712727164528751965056583473262863708544343306356002477236492316681182538739610484120611376826228682073923818703706597906776016830438287668195034454414647375475968919974197648576948805565475117361964101925978495290150681191310309203359084653193781496463183427232430292992000000000000000000000000000000000000000000000,
  9680322675255249156123346514615331205418161260462873360750859919944104623425228207640470674933540169424682360525991982916161596983449594045525553704253602287443197783274656957056546338783001340434094795097553229620273057440272298773179365935914105128629426348958748638226084106818484328004851174161755668480000000000000000000000000000000000000000000000,
  1848941630973752588819559184291528260234868800748408811903414244709323983074218587659329898912306172360114330860464468736986865023838872462695380757512438036901650776605459478797800350707553256022912105863632666857472153971092009065677258893759594079568220432651120989901182064402330506648926574264895332679680000000000000000000000000000000000000000000000,
  354996793146960497053355363383973425965094809743694491885455534984190204750249968830591340591162785093141951525209177997501478084577063512837513105442388103085116949108248219929177667335850225156399124325817472036634653562449665740610033707601842063277098323069015230061026956365247457276593902258859903874498560000000000000000000000000000000000000000000000,
  68514381077363375931297585133106871211263298280533036933892918251948709516798243984304128734094417522976396644365371353517785270323373257977640029350380903895427571177891906446331289795819093455185030994882772103070488137552785487937736505567155518212479976352319939401778202578492759254382623135959961447778222080000000000000000000000000000000000000000000000,
  13291789929008494930671731515822733014985079866423409165175226140878049646258859332955000974414316999457420949006882042582450342442734412047662165693973895355712948808511029850588270220388904130305896013007257787995674698685240384659920882080028170533221115412350068243944971300227595295350228888376232520868975083520000000000000000000000000000000000000000000000,
  2591899036156656511480987645585432937922090573952564787209169097471219681020477569926225190010791814894197085056341998303577816776333210349294122310324909594364025017659650820864712692975836305409649722536415268659156566243621875008684572005605493253978117505408263307569269403544381082593294633233365341569450141286400000000000000000000000000000000000000000000000,
  508012211086704676250273578534744855832729752494702698292997143104359057480013603705540137242115195719262628671043031667501252088161309228461647972823682280495348903461291560889483687823263915860291345617137392657194686983749887501702176113098676677779711031060019608283576803094698692188285748113739606947612227692134400000000000000000000000000000000000000000000000,
  100078405584080821221303894971344736599047761241456431563720437191558734323562679929991407036696693556694737848195477238497746661367777918006944650646265409257583733981874437495228286501182991424477395086576066353467353335798727837835328694280439305522603073118823862831864630209655642361092292378406702568679608855350476800000000000000000000000000000000000000000000000,
  19815524305648002601818171204326257846611456725808373449616646563928629396065410626138298593265945324225558093942704493222553838950820027765375040827960551033001579328411138624055200727234232302046524227142061137986535960488148111891395081467526982493475408477527124840709196781511817187496273890924527108598562553359394406400000000000000000000000000000000000000000000000,
  3943289336823952517761816069660925311475679888435866316473712666221797249817016714601521420059923119520886060694598194151288213951213185525309633124764149655567314286353816586186984944719612228107258321201270166459320656137141474266387621212037869516201606287027897843301130159520851620311758504293980894611113948118519486873600000000000000000000000000000000000000000000000,
  788657867364790503552363213932185062295135977687173263294742533244359449963403342920304284011984623904177212138919638830257642790242637105061926624952829931113462857270763317237396988943922445621451664240254033291864131227428294853277524242407573903240321257405579568660226031904170324062351700858796178922222789623703897374720000000000000000000000000000000000000000000000000,
  158520231340322891214025006000369197521322331515121825922243249182116249442644071926981161086408909404739619639922847404881786200838770058117447251615518816153806034311423426764716794777728411569911784512291060691664690376713087265508782372723922354551304572738521493300705432412738235136532691872618031963366780714364483372318720000000000000000000000000000000000000000000000000,
  32021086730745224025233051212074577899307110966054608836293136334787482387414102529250194539454599699757403167264415175786120812569431551739724344826334800863068818930907532206472792545101139137122180471482794259716267456096043627632774039290232315619363523693181341646742497347373123497579603758268842456600089704301625641208381440000000000000000000000000000000000000000000000000,
  6500280606341280477122309396051139313559343526109085593767506675961858924645062813437789491509283739050752842954676280684582524951594605003164041999745964575202970242974229037913976886655531244835802635711007234722402293587496856409453129975917160070730795309715812354288726961516744070008659562928575018689818209973230005165301432320000000000000000000000000000000000000000000000000,
  1326057243693621217332951116794432419966106079326253461128571361896219220627592813941309056267893882766353579962753961259654835090125299420645464567948176773341405929566742723734451284877728373946503737685045475883370067891849358707528438515087100654429082243182025720274900300149415790281766550837429303812722914834538921053721492193280000000000000000000000000000000000000000000000000,
  271841734957192349553254978942858646093051746261881959531357129188724940228656526857968356534918245967102483892364562058229241193475686381232320236429376238534988215561182258365562513399934316659033266225434322556090863917829118535043329895592855634157961859852315272656354561530630237007762142921673007281608197541080478816012905899622400000000000000000000000000000000000000000000000000,
  55999397401181624007970525662228881095168659729947683663459568612877337687103244532741481446193158669223111681827099783995223685855991394533857968704451505138207572405603545223305877760386469231760852842439470446554717967072798418218925958492128260636540143129576946167209039675309828823599001441864639500011288693462578636098658615322214400000000000000000000000000000000000000000000000000,
  11591875262044596169649898812081378386699912564099170518336130702865608901230371618277486659361983844529184118138209655287011302972190218668508599521821461563608967487959933861224316696399999130974496538384970382436826619184069272571317673407870549951763809627822427856612271212789134566484993298465980376502336759546753777672422333371698380800000000000000000000000000000000000000000000000000,
  2411110054505276003287178952912926704433581813332627467813915186196046651455917296601717225147292639662070296572747608299698351018215565483049788700538864005230665237495666243134657872851199819242695279984073839546859936790286408694834076068837074389966872402587064994175352412260139989828878606080923918312486045985724785755863845341313263206400000000000000000000000000000000000000000000000000,
  503922001391602684687020401158801681226618598986519140773108273914973750154286714989758900055784161689372691983704250134636955362807053185957405838412622577093209034636594244815143495425900762221723313516671432465293726789169859417220321898386948547503076332140696583782648654162369257874235628670913098927309583611016480222975543676334472010137600000000000000000000000000000000000000000000000000,
  105823620292236563784274284243348353057589905787169019562352737522144487532400210147849369011714673954768265316577892528273760626189481169051055226066650741189573897273684791411180134039439160066561895838501000817711682625725670477616267598661259194975646029749546282594356217374097544153589482020891750774735012558313460846824864172030239122128896000000000000000000000000000000000000000000000000000,
  22328783881661914958481873975346502495151470121092663127656427617172486869336444341196216861471796204456103981797935323465763492125980526669772652700063306391000092324747490987759008282321662774044560021923711172537165034028116470777032463317525690139861312277154265627409161865934581816407380706408159413469087649804140238680046340298380454769197056000000000000000000000000000000000000000000000000000,
  4733702182912325971198157282773458528972111665671644583063162654840567216299326200333597974632020795344694044141162288574741860330707871653991802372413420954892019572846468089404909755852192508097446724647826768577878987213960691804730882223315446309650598202756704313010742315578131345078364709758529795655446581758477730600169824143256656411069775872000000000000000000000000000000000000000000000000000,
  1008278564960325431865207501230746666671059784788060296192453645481040817071756480671056368596620429408419831402067567466420016250440776662300253905324058663392000169016297703043245777996517004224756152349987101707088224276573627354407677913566190063955577417187178018671288113218141976501691683178566846474610121914555756617836172542513667815557862260736000000000000000000000000000000000000000000000000000,
  215771612901509642419154405263379786667606793944644903385185080132942734853355886863606062879676771893401843920042459437813883477594326205732254335739348553965888036169487708451254596491254638904097816602897239765316879995186756253843243073503164673686493567278056095995655656228682382971362020200213305145566566089714931916216940924097924912529382523797504000000000000000000000000000000000000000000000000000,
  46390896773824573120118197131626654133535460698098654227814792228582687993471515675675303519130505957081396442809128779129984947682780134232434682183959939102665927776439857317019738245619747364381030569622906549543129198965152594576297260803180404842596116964782060639065966089166712338842834343045860606296811709288710361986642298681053856193817242616463360000000000000000000000000000000000000000000000000000,
  10020433703146107793945530580431357292843659510789309313207995121373860606589847385945865560132189286729581631646771816292076748699480508994205891351735346846175840399711009180476263461053865430706302603038547814701315906976472960428480208333486967446000761264392925098038248675260009865190052218097905890960111329206361438189114736515107632937864524405156085760000000000000000000000000000000000000000000000000000,
  2174434113582705391286180135953604532547074113841280120966134941338127751629996882750252826548685075220319214067349484135380654467787270451742678423326570265620157366737288992163349171048688798463267664859364875790185551813894632412980205208366671935782165194373264746274299962531422140746241331327245578338344158437780432087037897823778356347516601795918870609920000000000000000000000000000000000000000000000000000,
  474026636761029775300387269637885788095262156817399066370617417211711849855339320439555116187613346398029588666682187541512982673977624958479903896285192317905194305948729000291610119288614158064992350939341542922260450295429029866029684735423934482000512012373371714687797391831850026682680610229339536077759026539436134194974261725583681683758619191510313792962560000000000000000000000000000000000000000000000000000,
  103811833450665520790784812050696987592862412343010395535165214369364895118319311176262570445087322861168479918003399071591343205601099865907098953286457117621237553002771651063862616124206500616233324855715797899975038614698957540660500957057841651558112130709768405516627628811175155843507053640225358401029226812136513388699363317902826288743137602940758720658800640000000000000000000000000000000000000000000000000000,
  22838603359146414573972658651153337270429730715462287017736347161260276926030248458777765497919211029457065581960747795750095505232241970499561769723020565876672261660609763234049775547325430135571331468257475537994508495233770658945310210552725163342784668756149049213658078338458534285571551800849578848226429898670032945513859929938621783523490272646966918544936140800000000000000000000000000000000000000000000000000000,
  5047331342371357620847957561904887536764970488117165430919732722638521200652684909389886175040145637510011493613325262860771106656325475480403151108787545058744569826994757674725000395958920059961264254484902093896786377446663315626913556532152261098755411795108939876218435312799336077111312947987756925458041007606077280958563044516435414158691350254979688998430887116800000000000000000000000000000000000000000000000000000,
  1120507558006441391828246578742885033161823448362010725664180664425751706544896049884554730858912331527222551582158208355091185677704255556649499546150835003041294501592836203788950087902880253311400664495648264845086575793159256069174809550137801963923701418514184652520492639441452609118711474453282037451685103688549156372800995882648661943229479756605490957651656939929600000000000000000000000000000000000000000000000000000,
  249873185435436430377698987059663362395086628984728391823112288166942630559511819124255704981537449930570629002821280463185334406128048989132838398791636205678208673855202473444935869602342296488442348182529563060454306401874514103425982529680729837954985416328663177512069858595443931833472658803081894351725778122546461871134622081830651613340173985723024483556319497604300800000000000000000000000000000000000000000000000000000,
  55971593537537760404604573101364593176499404892579159768377152549395149245330647483833277915864388784447820896631966823753514906972682973565755801329326510071918742943565354051665634790924674413411085992886622125541764634019891159167420086648483483701916733257620551762703648325379440730697875571890344334786574299450407459134155346330065961388198972801957484316615567463363379200000000000000000000000000000000000000000000000000000,
  12593608545945996091036028947807033464712366100830310947884859323613908580199395683862487531069487476500759701742192535344540854068853669052295055299098464766181717162302204661624767827958051743017494348399489978246897042654475510812669519495908783832931264982964624146608320873210374164407022003675327475326979217376341678305184952924264841312344768880440433971238502679256760320000000000000000000000000000000000000000000000000000000,
  2846155531383795116574142542204389563024994738787650274221978207136743339125063424552922182021704169689171692593735512987866233019560929205818682497596253037157068078680298253527197529118519693921953722738284735083798731639911465443663311406075385146242465886150005057133480517345544561155986972830624009423897303127053219296971799360883854136589917766979538077499901605512027832320000000000000000000000000000000000000000000000000000000,
  646077305624121491462330357080396430806673805704796612248389053020040737981389397373513335318926846519441974218777961448245634895440330929720840926954349439434654453860427703550673839109903970520283495061590634864022312082259902655711571689179112428197039756156051147969300077437438615382409042832551650139224687809841080780412598454920634889005911333104355143592477664451230317936640000000000000000000000000000000000000000000000000000000,
  147305625682299700053411321414330386223921627700693627592632704088569288259756782601161040452715321006432770121881375210200004756160395451976351731345591672191101215480177516409553635317058105278624636874042664748997087154755257805502238345132837633628925064403579661737000417655736004307189261765821776231743228820643766417934072447721904754693347783947792972739084907494880512489553920000000000000000000000000000000000000000000000000000000
]
private def entry (n : ℕ) : ℕ := table[n]?.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_checked :
    decide (entry 0=1) && (List.range 228).all (fun n =>
      decide (entry (n+1)=(n+1)*entry n)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_valid : entry 0=1 ∧
    ∀ n<228, entry (n+1)=(n+1)*entry n := by
  simpa only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] using table_checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem entry_eq {n : ℕ} (hn : n≤228) : entry n=Nat.factorial n := by
  induction n with
  | zero => simpa using table_valid.1
  | succ n ih => rw [table_valid.2 n (by omega),ih (by omega),Nat.factorial_succ]

/-- Kernel-reducible factorial, with an exact fallback beyond the cache. -/
def factorial (n : ℕ) : ℕ := if n≤228 then entry n else Nat.factorial n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem factorial_eq (n : ℕ) : factorial n=Nat.factorial n := by
  unfold factorial
  split_ifs with hn
  · exact entry_eq hn
  · rfl

/-- Exact binomial evaluation with constant-time factorial lookups. -/
def choose (n k : ℕ) : ℕ :=
  if k≤n then factorial n / (factorial k * factorial (n-k)) else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choose_eq (n k : ℕ) : choose n k=Nat.choose n k := by
  unfold choose
  simp only [factorial_eq]
  split_ifs with hk
  · exact (Nat.choose_eq_factorial_div_factorial hk).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

end MO121687.CertifiedChoose

end

section


namespace MO121687.TopBox
open MO121687.TopOrder MO121687.GridDP
open Finset

def cachedGap (g d u v : ℕ) : ℤ :=
  let L := 2*u+v
  let c := MO121687.CertifiedChoose.choose
  (((g-1)^d*g^2*c L d : ℕ) : ℤ) -
    ((g^d*((g-u)*(g-v)*c L d + u*(g-v)*c (L-2) d +
      (g-u)*v*c (L-1) d + u*v*c (L-3) d) : ℕ) : ℤ)

theorem cachedGap_eq (g d u v : ℕ) : cachedGap g d u v = gap g d u v := by
  simp [cachedGap,gap,MO121687.CertifiedChoose.choose_eq,binom_eq_choose]

/-- Offset coordinates support the clipped rectangles in finite dimensions. -/
def certGap (g d a b h w : ℕ) (us vs : Array ℕ) : Bool :=
  MO121687.GridDP.Fast.check h w (fun i j =>
    (weight us i : ℤ) * weight vs j * cachedGap g d (a+i) (b+j))

theorem upperMass_of_certGap {g d a b h w : ℕ} {us vs : Array ℕ}
    (hc : certGap g d a b h w us vs = true) :
    UpperMass (range h ×ˢ range w) (fun z =>
      (weight us z.1 : ℚ) * (weight vs z.2 : ℚ) * (gap g d (a+z.1) (b+z.2) : ℚ)) := by
  have hh := MO121687.GridDP.Fast.upperMass_rat_of_check hc
  simpa only [Int.cast_mul,Int.cast_natCast,cachedGap_eq] using hh

theorem middle_hyper_upper_of_certGap {n s g d : ℕ} {us vs : Array ℕ}
    (hn : 229 ≤ n) (hs : s ≤ n-1) (hmid : n ≤ 2*s+1)
    (hdense : 34*(s-1) < 31*(n-1)) (hg : g ≤ 39)
    (hu : RefOK 229 229 114 g (weight us))
    (hv : RefOK 229 3893 650 g (weight vs))
    (href : certGap g d 0 0 (g+1) (g+1) us vs = true) :
    UpperMass (range (g+1) ×ˢ range (g+1))
      (fun z => (hyp n s g z.1 : ℚ)*(hyp n (2*n-2-2*s) g z.2 : ℚ)*
        (gap g d z.1 z.2 : ℚ)) := by
  refine upperMass_product_reweight (u:=fun i => (weight us i : ℚ))
    (v:=fun j => (weight vs j : ℚ)) (U:=fun i => (hyp n s g i : ℚ))
    (V:=fun j => (hyp n (2*n-2-2*s) g j : ℚ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; exact_mod_cast hu.1 i hi
  · intro i hi; exact_mod_cast hv.1 i hi
  · intro i hi; positivity
  · intro j hj; positivity
  · exact monotone_hyp_ratio_of_refOK (by decide) hn (by omega) (by omega) (by omega) hu
  · exact monotone_hyp_ratio_of_refOK (by decide) hn (by omega) (by omega) (by omega) hv
  · simpa only [Nat.zero_add] using upperMass_of_certGap href

end MO121687.TopBox

end

section


namespace MO121687.InfiniteGrid
open MO121687.TopBox
def ref12U : Array ℕ := #[85635882025846796875,1018694666185725375000,5554100484334346175000,18352679861278709100000,40934455516678164210000,64925605967322583929600,75087874727425249240320,63190834835547482477568,38071054771416557573760,16014015102262520249280,4464083855940437060640,740454100506866753280,55265777066816866368]
def ref12V : Array ℕ := #[410301669174806505895464883390659,986849528080015647852181958201400,1087877601876674665763660345535000,722904641592267091812745170280000,313580537723198575149863953410000,93471893958976476689997859608000,19615904733511194168998277340000,2917628461222510016631970320000,304972581281329295045585874000,21826219267418999951744798000,1014113210586529415021860200,27434725868316187747872000,326402458552533531896000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12U_edges : RefOK 229 229 114 12 (weight ref12U) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12V_edges : RefOK 229 3893 650 12 (weight ref12V) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d2 : certGap 12 2 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d3 : certGap 12 3 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d4 : certGap 12 4 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d5 : certGap 12 5 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d6 : certGap 12 6 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d7 : certGap 12 7 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d8 : certGap 12 8 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d9 : certGap 12 9 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d10 : certGap 12 10 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d11 : certGap 12 11 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d12 : certGap 12 12 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d13 : certGap 12 13 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d14 : certGap 12 14 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d15 : certGap 12 15 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d16 : certGap 12 16 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d17 : certGap 12 17 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d18 : certGap 12 18 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d19 : certGap 12 19 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d20 : certGap 12 20 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d21 : certGap 12 21 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d22 : certGap 12 22 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d23 : certGap 12 23 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d24 : certGap 12 24 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d25 : certGap 12 25 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d26 : certGap 12 26 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d27 : certGap 12 27 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d28 : certGap 12 28 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d29 : certGap 12 29 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d30 : certGap 12 30 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d31 : certGap 12 31 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d32 : certGap 12 32 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d33 : certGap 12 33 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d34 : certGap 12 34 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d35 : certGap 12 35 0 0 13 13 ref12U ref12V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref12_d36 : certGap 12 36 0 0 13 13 ref12U ref12V = true := by decide +kernel
end MO121687.InfiniteGrid

end

section


namespace MO121687.InfiniteGrid
open MO121687.TopBox
def ref13U : Array ℕ := #[1333473020116757265625,17184408833156819718750,102209875146776214675000,371510676620456154210000,920700372494173947390000,1642849708137430382647200,2171418744668603636194560,2151497471781735712926720,1569615201004402645112448,832728785317651052962560,312273294494119144860960,78382355496512609168640,11803190959270173602880,805301322973617195648]
def ref13V : Array ℕ := #[14636691444472872484808918785194978507,38137540149798264722983460911161754050,45863831817518727233930156507410065000,33706074364812303394244076372492750000,16334901735050622761450001413530062500,5507706165960422402605414058839425000,1328149374207272154277447265575875000,231717878721930958466743426149500000,29221546928755226158765221489562500,2628149627538090331689470489175000,163683003118600362763116144501250,6677342828147667706702378200000,159723585938849460022897350000,1689715584542490551725900000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13U_edges : RefOK 229 229 114 13 (weight ref13U) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13V_edges : RefOK 229 3893 650 13 (weight ref13V) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d2 : certGap 13 2 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d3 : certGap 13 3 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d4 : certGap 13 4 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d5 : certGap 13 5 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d6 : certGap 13 6 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d7 : certGap 13 7 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d8 : certGap 13 8 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d9 : certGap 13 9 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d10 : certGap 13 10 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d11 : certGap 13 11 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d12 : certGap 13 12 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d13 : certGap 13 13 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d14 : certGap 13 14 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d15 : certGap 13 15 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d16 : certGap 13 16 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d17 : certGap 13 17 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d18 : certGap 13 18 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d19 : certGap 13 19 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d20 : certGap 13 20 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d21 : certGap 13 21 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d22 : certGap 13 22 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d23 : certGap 13 23 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d24 : certGap 13 24 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d25 : certGap 13 25 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d26 : certGap 13 26 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d27 : certGap 13 27 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d28 : certGap 13 28 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d29 : certGap 13 29 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d30 : certGap 13 30 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d31 : certGap 13 31 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d32 : certGap 13 32 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d33 : certGap 13 33 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d34 : certGap 13 34 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d35 : certGap 13 35 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d36 : certGap 13 36 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d37 : certGap 13 37 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d38 : certGap 13 38 0 0 14 14 ref13U ref13V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref13_d39 : certGap 13 39 0 0 14 14 ref13U ref13V = true := by decide +kernel
end MO121687.InfiniteGrid

end

section


namespace MO121687.InfiniteGrid
open MO121687.TopBox
def ref14U : Array ℕ := #[153349397313427085546875,2128222940106344595937500,13713158248859142135562500,54375653578084946207100000,148232759971562005529790000,293887558900140324006888000,436998022364556481784155200,495083473784441629052359680,425249451679526124036946560,273190556836544055441917184,129211749855122188384690560,43629941509521777896129280,9942221184691909564825920,1368564859431275000826240,85854068821465077691584]
def ref14V : Array ℕ := #[14992850936288379048605935808968056317337,42070596213451819100312678341538486736900,54809827012591407862726199812827661567500,43942507009786512625065716778708578500000,23554928301942998022010902038310350125000,8873118622479498284019640767829529950000,2420330876263718955811601400301102875000,485217238043723427029360734357053000000,71774612934118114385073776249807625000,7788083396271207682906464216255250000,609555503613667750929844522122655000,33331811544151346599034560334800000,1202292672557032835412355985900000,25572155656466052009819770600000,241629328589576148896803700000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14U_edges : RefOK 229 229 114 14 (weight ref14U) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14V_edges : RefOK 229 3893 650 14 (weight ref14V) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d2 : certGap 14 2 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d3 : certGap 14 3 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d4 : certGap 14 4 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d5 : certGap 14 5 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d6 : certGap 14 6 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d7 : certGap 14 7 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d8 : certGap 14 8 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d9 : certGap 14 9 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d10 : certGap 14 10 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d11 : certGap 14 11 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d12 : certGap 14 12 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d13 : certGap 14 13 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d14 : certGap 14 14 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d15 : certGap 14 15 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d16 : certGap 14 16 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d17 : certGap 14 17 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d18 : certGap 14 18 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d19 : certGap 14 19 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d20 : certGap 14 20 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d21 : certGap 14 21 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d22 : certGap 14 22 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d23 : certGap 14 23 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d24 : certGap 14 24 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d25 : certGap 14 25 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d26 : certGap 14 26 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d27 : certGap 14 27 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d28 : certGap 14 28 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d29 : certGap 14 29 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d30 : certGap 14 30 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d31 : certGap 14 31 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d32 : certGap 14 32 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d33 : certGap 14 33 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d34 : certGap 14 34 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d35 : certGap 14 35 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d36 : certGap 14 36 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d37 : certGap 14 37 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d38 : certGap 14 38 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d39 : certGap 14 39 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d40 : certGap 14 40 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d41 : certGap 14 41 0 0 15 15 ref14U ref14V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem ref14_d42 : certGap 14 42 0 0 15 15 ref14U ref14V = true := by decide +kernel
end MO121687.InfiniteGrid

end

section


namespace MO121687.InfiniteGrid
open MO121687.TopBox
def c11_2_33U : Array ℕ := #[744659843703015625,8120029947857231250,40247104958944537500,119691390399643755000,237301191401032836000,329332783892216005440,326338849493195859936,226799200419981678720,108337118057759105460,33875323050508746840,6240191088251611260,513027567729776736]
def c11_2_33V : Array ℕ := #[1327837117070571216490177616151,2927547143710941781654261472550,2933866240228356703785491762500,1745022469244288119921335300000,669185953314550949957029350000,173592077287709682911489180000,31057480578706767208673650000,3828908741761824168808360000,318475962073234435093552500,17003910304938454309555000,523927056512982752129500,7049729126404611920000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33U_edges : RefOK 229 229 114 11 (weight c11_2_33U) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33V_edges : RefOK 229 3893 650 11 (weight c11_2_33V) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d2 : certGap 11 2 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d3 : certGap 11 3 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d4 : certGap 11 4 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d5 : certGap 11 5 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d6 : certGap 11 6 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d7 : certGap 11 7 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d8 : certGap 11 8 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d9 : certGap 11 9 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d10 : certGap 11 10 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d11 : certGap 11 11 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d12 : certGap 11 12 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d13 : certGap 11 13 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d14 : certGap 11 14 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d15 : certGap 11 15 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d16 : certGap 11 16 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d17 : certGap 11 17 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d18 : certGap 11 18 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d19 : certGap 11 19 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d20 : certGap 11 20 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d21 : certGap 11 21 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d22 : certGap 11 22 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d23 : certGap 11 23 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d24 : certGap 11 24 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d25 : certGap 11 25 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d26 : certGap 11 26 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d27 : certGap 11 27 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d28 : certGap 11 28 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d29 : certGap 11 29 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d30 : certGap 11 30 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d31 : certGap 11 31 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d32 : certGap 11 32 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem c11_2_33_d33 : certGap 11 33 0 0 12 12 c11_2_33U c11_2_33V = true := by decide +kernel
end MO121687.InfiniteGrid

end

section

namespace MO121687.InfiniteGrid
open MO121687.TopBox MO121687.Full
theorem reference11_all (d : ℕ) (h0 : 2≤d) (h1 : d≤33) :
    certGap 11 d 0 0 12 12 c11_2_33U c11_2_33V = true := by
  interval_cases d
  · exact c11_2_33_d2
  · exact c11_2_33_d3
  · exact c11_2_33_d4
  · exact c11_2_33_d5
  · exact c11_2_33_d6
  · exact c11_2_33_d7
  · exact c11_2_33_d8
  · exact c11_2_33_d9
  · exact c11_2_33_d10
  · exact c11_2_33_d11
  · exact c11_2_33_d12
  · exact c11_2_33_d13
  · exact c11_2_33_d14
  · exact c11_2_33_d15
  · exact c11_2_33_d16
  · exact c11_2_33_d17
  · exact c11_2_33_d18
  · exact c11_2_33_d19
  · exact c11_2_33_d20
  · exact c11_2_33_d21
  · exact c11_2_33_d22
  · exact c11_2_33_d23
  · exact c11_2_33_d24
  · exact c11_2_33_d25
  · exact c11_2_33_d26
  · exact c11_2_33_d27
  · exact c11_2_33_d28
  · exact c11_2_33_d29
  · exact c11_2_33_d30
  · exact c11_2_33_d31
  · exact c11_2_33_d32
  · exact c11_2_33_d33
theorem reference12_all (d : ℕ) (h0 : 2≤d) (h1 : d≤36) :
    certGap 12 d 0 0 13 13 ref12U ref12V = true := by
  interval_cases d
  · exact ref12_d2
  · exact ref12_d3
  · exact ref12_d4
  · exact ref12_d5
  · exact ref12_d6
  · exact ref12_d7
  · exact ref12_d8
  · exact ref12_d9
  · exact ref12_d10
  · exact ref12_d11
  · exact ref12_d12
  · exact ref12_d13
  · exact ref12_d14
  · exact ref12_d15
  · exact ref12_d16
  · exact ref12_d17
  · exact ref12_d18
  · exact ref12_d19
  · exact ref12_d20
  · exact ref12_d21
  · exact ref12_d22
  · exact ref12_d23
  · exact ref12_d24
  · exact ref12_d25
  · exact ref12_d26
  · exact ref12_d27
  · exact ref12_d28
  · exact ref12_d29
  · exact ref12_d30
  · exact ref12_d31
  · exact ref12_d32
  · exact ref12_d33
  · exact ref12_d34
  · exact ref12_d35
  · exact ref12_d36
theorem reference13_all (d : ℕ) (h0 : 2≤d) (h1 : d≤39) :
    certGap 13 d 0 0 14 14 ref13U ref13V = true := by
  interval_cases d
  · exact ref13_d2
  · exact ref13_d3
  · exact ref13_d4
  · exact ref13_d5
  · exact ref13_d6
  · exact ref13_d7
  · exact ref13_d8
  · exact ref13_d9
  · exact ref13_d10
  · exact ref13_d11
  · exact ref13_d12
  · exact ref13_d13
  · exact ref13_d14
  · exact ref13_d15
  · exact ref13_d16
  · exact ref13_d17
  · exact ref13_d18
  · exact ref13_d19
  · exact ref13_d20
  · exact ref13_d21
  · exact ref13_d22
  · exact ref13_d23
  · exact ref13_d24
  · exact ref13_d25
  · exact ref13_d26
  · exact ref13_d27
  · exact ref13_d28
  · exact ref13_d29
  · exact ref13_d30
  · exact ref13_d31
  · exact ref13_d32
  · exact ref13_d33
  · exact ref13_d34
  · exact ref13_d35
  · exact ref13_d36
  · exact ref13_d37
  · exact ref13_d38
  · exact ref13_d39
theorem reference14_all (d : ℕ) (h0 : 2≤d) (h1 : d≤42) :
    certGap 14 d 0 0 15 15 ref14U ref14V = true := by
  interval_cases d
  · exact ref14_d2
  · exact ref14_d3
  · exact ref14_d4
  · exact ref14_d5
  · exact ref14_d6
  · exact ref14_d7
  · exact ref14_d8
  · exact ref14_d9
  · exact ref14_d10
  · exact ref14_d11
  · exact ref14_d12
  · exact ref14_d13
  · exact ref14_d14
  · exact ref14_d15
  · exact ref14_d16
  · exact ref14_d17
  · exact ref14_d18
  · exact ref14_d19
  · exact ref14_d20
  · exact ref14_d21
  · exact ref14_d22
  · exact ref14_d23
  · exact ref14_d24
  · exact ref14_d25
  · exact ref14_d26
  · exact ref14_d27
  · exact ref14_d28
  · exact ref14_d29
  · exact ref14_d30
  · exact ref14_d31
  · exact ref14_d32
  · exact ref14_d33
  · exact ref14_d34
  · exact ref14_d35
  · exact ref14_d36
  · exact ref14_d37
  · exact ref14_d38
  · exact ref14_d39
  · exact ref14_d40
  · exact ref14_d41
  · exact ref14_d42
theorem infinite_11_14 {n s g : ℕ} (hn : 229 ≤ n) (hs : s ≤ n-1)
    (hmid : n ≤ 2*s+1) (hdense : 34*(s-1)<31*(n-1)) (hlo : 11 ≤ g) (hhi : g ≤ 14) :
    ComponentCertificate (n-g) g 0 s (2*n-2-2*s) := by
  apply qZero_cert_of_hyper (by omega) (by omega) (by omega) (by omega)
  intro d hd hdeg
  interval_cases g
  · exact middle_hyper_upper_of_certGap hn hs hmid hdense (by decide) c11_2_33U_edges c11_2_33V_edges (reference11_all d hd hdeg)
  · exact middle_hyper_upper_of_certGap hn hs hmid hdense (by decide) ref12U_edges ref12V_edges (reference12_all d hd hdeg)
  · exact middle_hyper_upper_of_certGap hn hs hmid hdense (by decide) ref13U_edges ref13V_edges (reference13_all d hd hdeg)
  · exact middle_hyper_upper_of_certGap hn hs hmid hdense (by decide) ref14U_edges ref14V_edges (reference14_all d hd hdeg)
end MO121687.InfiniteGrid

end

section


namespace MO121687.TopBox


def refU3 : Array ℕ := #[13225,39330,38985,12656]
def refV3 : Array ℕ := #[5654666679,3400123350,667166175,42242200]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem checkRef_3 : checkRef 3 refU3 refV3 = true := by decide +kernel

def refU4 : Array ℕ := #[1520875,6030600,8967240,5873280,1417248]
def refV4 : Array ℕ := #[18145825372911,14547994440200,4304556161100,547965818400,25303077800]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem checkRef_4 : checkRef 4 refU4 refV4 = true := by decide +kernel

def refU5 : Array ℕ := #[34371775,170364450,337766040,334776960,162983520,31179456]
def refV5 : Array ℕ := #[4826789549194326,4837208151366500,1918516766801375,368278693783000,34190783877250,1227199273300]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem checkRef_5 : checkRef 5 refU5 refV5 = true := by decide +kernel

end MO121687.TopBox

end

section


namespace MO121687.TopBox


def refU6 : Array ℕ := #[3952754125,23510294100,58264641900,77010657120,56735727480,21898000080,3459249288]
def refV6 : Array ℕ := #[43785876624834243,52656465876303900,26245309369842810,6753179019140840,945424018182930,68225267028204,1981050255470]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem checkRef_6 : checkRef 6 refU6 refV6 = true := by decide +kernel

def refU7 : Array ℕ := #[55338557750,384001470300,1141986981240,1886761099440,1869915018195,1092162753990,348086959605,46699865388]
def refV7 : Array ℕ := #[425992793683012350147,597677215928987416950,359380379605774117500,116209088628428796000,21807407295873699500,2373059092464660600,138538787687800500,3344313274874000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem checkRef_7 : checkRef 7 refU7 refV7 = true := by decide +kernel

def refU8 : Array ℕ := #[3181967070625,25234382334000,87552335228400,173582021148480,215090765336160,168999887049840,81508795081560,22062530999520,2565968279292]
def refV8 : Array ℕ := #[224214207075158833627371,359517075791189002424400,252205164176674369570000,98390361705403047280000,23203081362809616268000,3384509612319598162400,297950752720562942000,14460810600555176000,295971724826349000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem checkRef_8 : checkRef 8 refU8 refV8 = true := by decide +kernel

def refU9 : Array ℕ := #[117732781613125,1050381164652750,4164989661579600,9633802173740640,14325044971388256,14195990512186560,9210493844216280,3772692800917920,885259056355740,90664212534984]
def refV9 : Array ℕ := #[234752274807691298807857437,423466175647546746230640150,339504180290971797779730000,155358381132831411655120000,44201869996152318990540000,8102516011893118000785600,956123965480286480878000,69975862496086496664000,2879508910835549421000,50709822186914462000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem checkRef_9 : checkRef 9 refU9 refV9 = true := by decide +kernel

end MO121687.TopBox

end

section


namespace MO121687.TopBox


def refU10 : Array ℕ := #[13539269885509375,134215371038962500,598717263852067500,1582696071400248000,2745633619516082400,3266110253476522368,2672717850067124160,1472722080649231680,522946668018145320,108055256939421840,9865914764034168]
def refV10 : Array ℕ := #[16667411511346082215357878027,33406776078862021091528278500,30130996000823747052951037500,15843528413578683896387400000,5287481266963978158035050000,1169340378989120438749740000,173406119193924684486510000,17011556268934967257180000,1055601789358577549107500,37375443943673545515000,572790491520374718500]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000000 in
theorem checkRef_10 : checkRef 10 refU10 refV10 = true := by decide +kernel

end MO121687.TopBox

end

section


namespace MO121687.TopBox
open MO121687.Full

theorem ref_exists_2_10 {g : ℕ} (hlo : 2 ≤ g) (hhi : g ≤ 10) :
    ∃ us vs, RefOK 229 229 114 g (weight us) ∧ RefOK 229 3893 650 g (weight vs) ∧
      checkRef g us vs = true := by
  interval_cases g
  · exact ⟨#[13225,26220,12882],#[3505683,1405300,137150],by decide +kernel,by decide +kernel,checkRef_two⟩
  · exact ⟨refU3,refV3,by decide +kernel,by decide +kernel,checkRef_3⟩
  · exact ⟨refU4,refV4,by decide +kernel,by decide +kernel,checkRef_4⟩
  · exact ⟨refU5,refV5,by decide +kernel,by decide +kernel,checkRef_5⟩
  · exact ⟨refU6,refV6,by decide +kernel,by decide +kernel,checkRef_6⟩
  · exact ⟨refU7,refV7,by decide +kernel,by decide +kernel,checkRef_7⟩
  · exact ⟨refU8,refV8,by decide +kernel,by decide +kernel,checkRef_8⟩
  · exact ⟨refU9,refV9,by decide +kernel,by decide +kernel,checkRef_9⟩
  · exact ⟨refU10,refV10,by decide +kernel,by decide +kernel,checkRef_10⟩

/-- Actual raw-component certificates for every n ≥ 229 and every top size from 2
through 10 in the middle-density q=0 regime. -/
theorem largeN_cert_2_10 {n s g : ℕ} (hn : 229 ≤ n) (hs : s ≤ n-1)
    (hmid : n ≤ 2*s+1) (hdense : 34*(s-1)<31*(n-1)) (hlo : 2 ≤ g) (hhi : g ≤ 10) :
    ComponentCertificate (n-g) g 0 s (2*n-2-2*s) := by
  obtain ⟨us,vs,hu,hv,href⟩ := ref_exists_2_10 hlo hhi
  apply qZero_cert_of_hyper (by omega) (by omega) (by omega) (by omega)
  intro d hd hdeg
  exact middle_hyper_upper hn hs hmid hdense (by omega) hd hdeg hu hv href

end MO121687.TopBox

end

section


namespace MO121687.Full

/-- All remaining non-dense components above the finite-dimensional cutoff. -/
theorem infinite_middle_certificate (k g n s : ℕ) (hn : k+g=n) (hn229 : 229≤n)
    (hg : 2≤g) (hs : s<n) (hq : baseline n s=0) (hdense : 34*(s-1)<31*(n-1)) :
    ComponentCertificate k g 0 s (singletons n s) := by
  by_cases hlarge : 15≤g
  · exact infinite_moderate_qZero k g n s hn hlarge hn229 hs hq
  have hmod := Nat.mod_add_div (baseSlots n s) n
  change (baseSlots n s)/n=0 at hq
  rw [hq,Nat.mul_zero,Nat.add_zero] at hmod
  have hbase : baseSlots n s<n := by
    rw [←hmod]
    exact Nat.mod_lt _ (by omega)
  have hmid : n≤2*s+1 := by dsimp [baseSlots] at hbase; omega
  have hb : singletons n s=2*n-2-2*s := by
    change (baseSlots n s)%n=_
    rw [hmod]
    dsimp [baseSlots]
    omega
  rw [hb,show k=n-g by omega]
  by_cases hlow : g≤10
  · exact MO121687.TopBox.largeN_cert_2_10 hn229 (by omega) hmid hdense hg hlow
  · exact MO121687.InfiniteGrid.infinite_11_14 hn229 (by omega) hmid hdense (by omega) (by omega)

end MO121687.Full

end

section


namespace MO121687.Full

/-- Exact registered root with only the two finite-width residual families. -/
theorem root_two_obligations (ends : ThreeEndpoints) (finite : FiniteMiddleGrids) :
    OMA.R_mo_121687_R1.RootStatement := by
  apply root_from_remaining four_endpoint
  · intro n hn hn'
    by_cases h : n=4
    · subst n; exact endpoint_three_four
    · exact ends n (by omega) hn'
  · intro e g n s hn he hcut hg hg' hs hq hd
    by_cases hfinite : n≤228
    · by_cases hmod : 15≤g ∧ 40≤n ∧ (n+2)*g^(2*g)≤8*n*(g-1)^(2*g)
      · exact moderate_qZero_nat e g n s he hmod.1 hmod.2.1 hmod.2.2 hs hq
      · exact finite e g n s hn hfinite he hcut hg hg' hs hq hd (by omega)
    · exact infinite_middle_certificate e g n s he (by omega) hg hs hq hd

end MO121687.Full

end
