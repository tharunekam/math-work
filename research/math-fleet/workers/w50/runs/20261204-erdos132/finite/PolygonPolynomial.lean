import CyclotomicRadiusWitness
import Mathlib.Data.ZMod.Basic

namespace Erdos132.PolygonPolynomial

open Polynomial
open scoped Polynomial

/-- Integer polynomials in the primitive angle, written independently of the
chosen characteristic. -/
inductive Expr where
  | lit (i : ℤ)
  | power (k : ℕ)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  deriving Inhabited, Repr

def Expr.value {K : Type*} [CommRing K] (z : K) : Expr → K
  | .lit i => (i : K)
  | .power k => z^k
  | .add a b => a.value z+b.value z
  | .sub a b => a.value z-b.value z
  | .mul a b => a.value z*b.value z

noncomputable def Expr.poly : Expr → ℤ[X]
  | .lit i => C i
  | .power k => X^k
  | .add a b => a.poly+b.poly
  | .sub a b => a.poly-b.poly
  | .mul a b => a.poly*b.poly

theorem Expr.aeval {K : Type*} [CommRing K] (z : K) (x : Expr) :
    Polynomial.aeval z x.poly = x.value z := by
  induction x <;> simp [Expr.poly,Expr.value, *]

theorem Expr.nonzero {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : IsPrimitiveRoot z N)
    {S : Type*} [CommRing S] (w : S) (zeroRoot : Polynomial.aeval w (cyclotomic N ℤ)=0)
    (x : Expr) (test : x.value w ≠ 0) : x.value z ≠ 0 := by
  simpa only [Expr.aeval] using
    Erdos132.CyclotomicRadiusWitness.nonzero_of_residue hN hz w zeroRoot x.poly
      (by simpa only [Expr.aeval] using test)

def evalCoeffs {K : Type*} [CommRing K] (z : K) : List ℤ → K
  | [] => 0
  | a::v => (a:K)+z*evalCoeffs z v

def plus : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a::as, [] => a::as
  | a::as, b::bs => (a+b)::plus as bs

def scaled (k : ℤ) (a : List ℤ) : List ℤ := a.map (fun z => k*z)

def product : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::as, b => plus (scaled a b) (0::product as b)

def monomial : ℕ → List ℤ
  | 0 => [1]
  | k+1 => 0::monomial k

def Expr.coeffs : Expr → List ℤ
  | .lit i => [i]
  | .power k => monomial k
  | .add a b => plus a.coeffs b.coeffs
  | .sub a b => plus a.coeffs (scaled (-1) b.coeffs)
  | .mul a b => product a.coeffs b.coeffs

private theorem plus_sound {K : Type*} [CommRing K] (z : K) (a b : List ℤ) :
    evalCoeffs z (plus a b) = evalCoeffs z a+evalCoeffs z b := by
  induction a generalizing b with
  | nil => simp [plus,evalCoeffs]
  | cons x xs ih =>
    cases b with
    | nil => simp [plus,evalCoeffs]
    | cons y ys => simp only [plus,evalCoeffs,Int.cast_add,ih]; ring

private theorem scale_sound {K : Type*} [CommRing K] (z : K) (k : ℤ) (a : List ℤ) :
    evalCoeffs z (scaled k a) = (k:K)*evalCoeffs z a := by
  induction a with
  | nil => simp [scaled,evalCoeffs]
  | cons x xs ih =>
    change (↑(k*x) : K)+z*evalCoeffs z (scaled k xs) = _
    rw [Int.cast_mul,ih]
    simp only [evalCoeffs]
    ring

private theorem product_sound {K : Type*} [CommRing K] (z : K) (a b : List ℤ) :
    evalCoeffs z (product a b) = evalCoeffs z a*evalCoeffs z b := by
  induction a with
  | nil => simp [product,evalCoeffs]
  | cons x xs ih =>
    rw [product,plus_sound,scale_sound]
    simp only [evalCoeffs,Int.cast_zero,zero_add,ih]
    ring

private theorem monomial_sound {K : Type*} [CommRing K] (z : K) (k : ℕ) :
    evalCoeffs z (monomial k) = z^k := by
  induction k with
  | zero => simp [monomial,evalCoeffs]
  | succ k ih => simp [monomial,evalCoeffs,ih,pow_succ,mul_comm]

theorem Expr.coeffs_sound {K : Type*} [CommRing K] (z : K) (x : Expr) :
    evalCoeffs z x.coeffs = x.value z := by
  induction x <;> simp [Expr.coeffs,Expr.value,evalCoeffs,plus_sound,scale_sound,product_sound,
    monomial_sound,sub_eq_add_neg, *]

private theorem all_zero {K : Type*} [CommRing K] (z : K) (v : List ℤ)
    (cert : v.all (fun i => i == 0) = true) : evalCoeffs z v = 0 := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at cert
    simp [evalCoeffs,cert.1,ih cert.2]

/-- The supplied integral quotient proves the entire expression zero at
every complex root of relation. This is a finite integer equality independent
of the numerical approximation of a chosen root. -/
theorem Expr.zero {K : Type*} [CommRing K] (z : K) (x : Expr) (relation quotient : List ℤ)
    (vanishes : evalCoeffs z relation = 0)
    (cert : (plus x.coeffs (scaled (-1) (product relation quotient))).all (fun i => i == 0) = true) :
    x.value z = 0 := by
  have eq := all_zero z _ cert
  rw [plus_sound,scale_sound,product_sound,vanishes,zero_mul,mul_zero,add_zero,x.coeffs_sound] at eq
  exact eq

/-- The characteristic-independent, finite check for a primitive residue. -/
theorem primitive_of_bounded {K : Type*} [CommMonoid K] {w : K} {n : ℕ} (positive : 0 < n)
    (power : w^n = 1) (bounded : ∀ j : Fin n, 0 < j.val → w^j.val ≠ 1) :
    IsPrimitiveRoot w n := by
  refine ⟨power,?_⟩
  intro k hk
  have division := Nat.mod_add_div k n
  have reduced : w^(k%n) = 1 := by
    calc
      w^(k%n) = w^(k%n)*((w^n)^(k/n)) := by simp [power]
      _ = w^k := by rw [←pow_mul,←pow_add,division]
      _ = 1 := hk
  apply Nat.dvd_of_mod_eq_zero
  by_contra ne
  exact bounded ⟨k%n,Nat.mod_lt k positive⟩ (Nat.pos_of_ne_zero ne) reduced

/-- Quotient candidates are generated by elementary monic long division.
Only the final coefficient identity is used by the soundness theorem. -/
def trim (v : List ℤ) : List ℤ := (v.reverse.dropWhile (fun a => a == 0)).reverse

def quotientCandidate (relation : List ℤ) : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | fuel+1, input =>
    let v := trim input
    if relation.isEmpty || v.length < relation.length then []
    else
      let term := List.replicate (v.length-relation.length) (0:ℤ) ++ [v.getLastD 0]
      let rest := plus v (scaled (-1) (product relation term))
      plus term (quotientCandidate relation fuel rest)

def Expr.zeroCheck (relation : List ℤ) (e : Expr) : Bool :=
  let v := e.coeffs
  let q := quotientCandidate relation v.length v
  (plus v (scaled (-1) (product relation q))).all (fun i => i == 0)

theorem Expr.zeroCheck_sound {K : Type*} [CommRing K] (z : K) (relation : List ℤ) (e : Expr)
    (root : evalCoeffs z relation = 0) (check : e.zeroCheck relation = true) : e.value z = 0 :=
  e.zero z relation (quotientCandidate relation e.coeffs.length e.coeffs) root check

def difference (k : ℕ) : List ℤ := plus (monomial k) [-1]

def factors : List ℕ → List ℤ
  | [] => [1]
  | k::l => product (difference k) (factors l)

private theorem difference_sound {K : Type*} [CommRing K] (z : K) (k : ℕ) :
    evalCoeffs z (difference k) = z^k-1 := by
  simp [difference,plus_sound,monomial_sound,evalCoeffs,sub_eq_add_neg]

private theorem factors_nonzero {n : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z n) (l : List ℕ)
    (bounds : ∀ k ∈ l, 0 < k ∧ k < n) : evalCoeffs z (factors l) ≠ 0 := by
  induction l with
  | nil => simp [factors,evalCoeffs]
  | cons k l ih =>
    have hk := bounds k (by simp)
    change evalCoeffs z (product (difference k) (factors l)) ≠ 0
    rw [product_sound,difference_sound]
    exact mul_ne_zero (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hk.1.ne' hk.2))
      (ih (fun j hj => bounds j (List.mem_cons_of_mem k hj)))

/-- A finite integer identity proves a supplied relation at every primitive
n-th root. The listed proper exponents have a nonzero product there. -/
theorem primitive_relation {n : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z n)
    (relation q : List ℤ) (proper : List ℕ) (valid : ∀ k ∈ proper, 0 < k ∧ k < n)
    (cert : (plus (product relation (factors proper))
      (scaled (-1) (product (difference n) q))).all (fun i => i == 0) = true) :
    evalCoeffs z relation = 0 := by
  have he := all_zero z _ cert
  rw [plus_sound,scale_sound,product_sound,product_sound,difference_sound,hz.pow_eq_one,
    sub_self,zero_mul,mul_zero,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_right (factors_nonzero hz proper valid)

end Erdos132.PolygonPolynomial
#print axioms Erdos132.PolygonPolynomial.Expr.nonzero
#print axioms Erdos132.PolygonPolynomial.Expr.coeffs_sound
#print axioms Erdos132.PolygonPolynomial.Expr.zero
#print axioms Erdos132.PolygonPolynomial.primitive_of_bounded
#print axioms Erdos132.PolygonPolynomial.Expr.zeroCheck_sound
#print axioms Erdos132.PolygonPolynomial.primitive_relation
