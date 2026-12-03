import TopKernel
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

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

#print axioms elem_ofFn
#print axioms elemMean_delete
end MO121687.Full
