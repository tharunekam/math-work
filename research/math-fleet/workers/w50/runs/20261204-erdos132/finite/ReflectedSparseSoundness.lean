import ReflectedSparseCore
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace Erdos132.ReflectedSparse

/-- Each prime can be assigned an arbitrary real value. Positive composite
keys evaluate multiplicatively by the fundamental theorem of arithmetic. -/
noncomputable def monomial (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k=0 then 0 else (k.primeFactorsList.map x).prod

theorem monomial_one (x : ℕ → ℝ) : monomial x 1=1 := by simp [monomial]

theorem monomial_prime (x : ℕ → ℝ) {k : ℕ} (prime : k.Prime) :
    monomial x k = x k := by simp [monomial,prime.ne_zero,Nat.primeFactorsList_prime prime]

theorem monomial_mul (x : ℕ → ℝ) (a b : ℕ) : monomial x (a*b)=monomial x a*monomial x b := by
  by_cases ha : a=0
  · simp [ha,monomial]
  by_cases hb : b=0
  · simp [hb,monomial]
  simp only [monomial,if_neg ha,if_neg hb,if_neg (Nat.mul_ne_zero ha hb)]
  simpa only [List.map_append,List.prod_append] using ((Nat.perm_primeFactorsList_mul ha hb).map x).prod_eq

noncomputable def eval (x : ℕ → ℝ) : Poly → ℝ
  | [] => 0
  | (k,c)::p => (c : ℝ)*monomial x k+eval x p

theorem eval_insert (x : ℕ → ℝ) (k : ℕ) (c : ℤ) (p : Poly) :
    eval x (insert k c p) = (c : ℝ)*monomial x k + eval x p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨l,d⟩ := t
    by_cases same : k=l
    · subst l
      by_cases cancel : c+d=0
      · have zero : (c : ℝ)+(d : ℝ)=0 := by exact_mod_cast cancel
        simp only [insert,if_pos rfl,if_true,if_pos cancel,eval]
        rw [←add_assoc,←add_mul,zero,zero_mul,zero_add]
      · simp only [insert,if_pos rfl,if_true,if_neg cancel,eval,Int.cast_add]
        ring
    · by_cases order : k<l
      · simp only [insert,if_neg same,if_pos order,eval]
      · simp only [insert,if_neg same,if_neg order,eval,ih]
        ring

theorem eval_add (x : ℕ → ℝ) (p q : Poly) :
    eval x (add p q) = eval x p + eval x q := by
  induction p with
  | nil => simp only [add,eval,zero_add]
  | cons t p ih =>
    obtain ⟨k,c⟩ := t
    simp only [add,eval_insert,eval,ih]
    ring

theorem eval_neg (x : ℕ → ℝ) (p : Poly) : eval x (neg p) = -eval x p := by
  induction p with
  | nil => simp [neg,eval]
  | cons t p ih =>
    obtain ⟨k,c⟩ := t
    change ((-c : ℤ) : ℝ)*monomial x k+eval x (neg p) = -((c : ℝ)*monomial x k+eval x p)
    rw [ih,Int.cast_neg]
    ring

theorem eval_sub (x : ℕ → ℝ) (p q : Poly) : eval x (sub p q)=eval x p-eval x q := by
  rw [sub,eval_add,eval_neg,sub_eq_add_neg]

theorem eval_shift (x : ℕ → ℝ) (k : ℕ) (c : ℤ) (q : Poly) :
    eval x (shift k c q) = (c : ℝ)*monomial x k*eval x q := by
  induction q with
  | nil => simp [shift,eval]
  | cons t q ih =>
    obtain ⟨l,d⟩ := t
    change ((c*d : ℤ) : ℝ)*monomial x (k*l)+eval x (shift k c q) =
      (c : ℝ)*monomial x k*((d : ℝ)*monomial x l+eval x q)
    rw [ih,Int.cast_mul,monomial_mul]
    ring

theorem eval_mul (x : ℕ → ℝ) (p q : Poly) : eval x (mul p q) = eval x p*eval x q := by
  induction p with
  | nil => simp [mul,eval]
  | cons t p ih =>
    obtain ⟨k,c⟩ := t
    simp only [mul,eval_add,eval_shift,ih,eval]
    ring

theorem eval_constant (x : ℕ → ℝ) (c : ℤ) : eval x (constant c)=c := by
  simp only [constant,eval,monomial_one,mul_one,add_zero]

theorem eval_variable (x : ℕ → ℝ) (k : ℕ) : eval x (indeterminate k)=monomial x k := by
  simp only [indeterminate,eval,Int.cast_one,one_mul,add_zero]

theorem eval_zero (x : ℕ → ℝ) {p : Poly} (h : isZero p=true) : eval x p=0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨k,c⟩ := t
    have both : c=0 ∧ isZero p=true := by simpa [isZero] using h
    simp only [eval,both.1,Int.cast_zero,zero_mul,zero_add,ih both.2]

/-- Equality of the sparse reflection implies equality at every real
specialization, independently of the number of colours and polynomial degree. -/
theorem equal_of_checked (x : ℕ → ℝ) {a b : Poly} (checked : isZero (sub a b)=true) :
    eval x a=eval x b := sub_eq_zero.mp ((eval_sub x a b).symm.trans (eval_zero x checked))

end Erdos132.ReflectedSparse
#print axioms Erdos132.ReflectedSparse.equal_of_checked
