import PackedIndices
import IntegerHittingCore
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace Erdos132.FiveColourPacking
open Erdos132.IntegerHitting

abbrev Coefficient := Four × Int

def plus (a b : Four) : Four :=
  (a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,a.2.2.2+b.2.2.2)

def total (a : Four) : Nat := a.1+a.2.1+a.2.2.1+a.2.2.2

def unitPower : Nat → Four
  | 0 => (1,0,0,0)
  | 1 => (0,1,0,0)
  | 2 => (0,0,1,0)
  | _ => (0,0,0,1)

def negative (ts : List Coefficient) := ts.map (fun t => (t.1,-t.2))

def scale (t : Coefficient) (xs : List Coefficient) : List Coefficient :=
  xs.map fun u => (plus t.1 u.1,t.2*u.2)

def multiply (xs ys : List Coefficient) := xs.flatMap fun t => scale t ys

def expand : Expr → List Coefficient
  | .lit c => [((0,0,0,0),c)]
  | .var i => [(unitPower i,1)]
  | .add f g => expand f ++ expand g
  | .sub f g => expand f ++ negative (expand g)
  | .mul f g => multiply (expand f) (expand g)

def mass : List Coefficient → Nat
  | [] => 0
  | t :: ts => t.2.natAbs + mass ts

theorem mass_append (xs ys : List Coefficient) : mass (xs++ys) = mass xs + mass ys := by
  induction xs with
  | nil => simp [mass]
  | cons t ts ih => simp [mass,ih,Nat.add_assoc]

theorem mass_negative (ts : List Coefficient) : mass (negative ts) = mass ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (-t.2).natAbs + mass (negative ts) = t.2.natAbs + mass ts
    simp [ih]

theorem mass_scale (t : Coefficient) (xs : List Coefficient) :
    mass (scale t xs) = t.2.natAbs * mass xs := by
  induction xs with
  | nil => simp [scale,mass]
  | cons u us ih =>
    change (t.2*u.2).natAbs + mass (scale t us) = t.2.natAbs * (u.2.natAbs + mass us)
    rw [Int.natAbs_mul,ih,Nat.mul_add]

theorem mass_multiply (xs ys : List Coefficient) :
    mass (multiply xs ys) = mass xs * mass ys := by
  induction xs with
  | nil => simp [multiply,mass]
  | cons u us ih =>
    change mass (scale u ys ++ multiply us ys) = (u.2.natAbs+mass us)*mass ys
    rw [mass_append,mass_scale,ih,Nat.add_mul]

theorem mass_expand (f : Expr) : mass (expand f) = f.majorant (fun _ => 1) := by
  induction f with
  | lit c => simp [expand,mass,Expr.majorant]
  | var i => simp [expand,mass,Expr.majorant]
  | add f g hf hg => simp only [expand,mass_append,Expr.majorant,hf,hg]
  | sub f g hf hg => simp only [expand,mass_append,mass_negative,Expr.majorant,hf,hg]
  | mul f g hf hg => simp only [expand,mass_multiply,Expr.majorant,hf,hg]

theorem total_plus (u v : Four) : total (plus u v) = total u + total v := by
  simp only [total,plus]
  omega

theorem total_unit (i : Nat) : total (unitPower i)=1 := by
  rcases i with _ | i
  · rfl
  rcases i with _ | i
  · rfl
  rcases i with _ | i <;> rfl

theorem degree_bound (f : Expr) {t : Coefficient} (ht : t ∈ expand f) :
    total t.1 ≤ f.degree := by
  induction f generalizing t with
  | lit c =>
    simp only [expand,List.mem_singleton] at ht
    subst t
    decide
  | var i =>
    simp only [expand,List.mem_singleton] at ht
    subst t
    exact (total_unit i).le
  | add f g hf hg =>
    rcases List.mem_append.mp ht with l|r
    · exact (hf l).trans (Nat.le_max_left _ _)
    · exact (hg r).trans (Nat.le_max_right _ _)
  | sub f g hf hg =>
    rcases List.mem_append.mp ht with l|r
    · exact (hf l).trans (Nat.le_max_left _ _)
    · obtain ⟨u,hu,eq⟩ := List.mem_map.mp r
      subst t
      exact (hg hu).trans (Nat.le_max_right _ _)
  | mul f g hf hg =>
    obtain ⟨u,hu,inside⟩ := List.mem_flatMap.mp ht
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp inside
    subst t
    exact (total_plus u.1 v.1).le.trans (Nat.add_le_add (hf hu) (hg hv))

section
variable {R : Type} [CommRing R]

def monomial (x : Nat → R) (u : Four) : R :=
  x 0 ^ u.1 * x 1 ^ u.2.1 * x 2 ^ u.2.2.1 * x 3 ^ u.2.2.2

def polynomial (v : Four → R) : List Coefficient → R
  | [] => 0
  | t::ts => (t.2 : R) * v t.1 + polynomial v ts

def circuit (x : Nat → R) : Expr → R
  | .lit c => c
  | .var i => x i
  | .add f g => circuit x f + circuit x g
  | .sub f g => circuit x f - circuit x g
  | .mul f g => circuit x f * circuit x g

theorem monomial_plus (x : Nat → R) (u v : Four) :
    monomial x (plus u v) = monomial x u * monomial x v := by
  simp only [monomial,plus,pow_add]
  ring

theorem polynomial_append (v : Four → R) (xs ys : List Coefficient) :
    polynomial v (xs++ys) = polynomial v xs + polynomial v ys := by
  induction xs with
  | nil => simp [polynomial]
  | cons t ts ih => simp [polynomial,ih,add_assoc]

theorem polynomial_negative (v : Four → R) (ts : List Coefficient) :
    polynomial v (negative ts) = -polynomial v ts := by
  induction ts with
  | nil => simp [negative,polynomial]
  | cons t ts ih =>
    change ((-t.2 : Int) : R)*v t.1 + polynomial v (negative ts) =
      -((t.2 : R)*v t.1 + polynomial v ts)
    rw [ih,Int.cast_neg]
    ring

theorem polynomial_scale (x : Nat → R) (t : Coefficient) (ts : List Coefficient) :
    polynomial (monomial x) (scale t ts) = (t.2 : R)*monomial x t.1*polynomial (monomial x) ts := by
  induction ts with
  | nil => simp [scale,polynomial]
  | cons u us ih =>
    change ((t.2*u.2 : Int) : R)*monomial x (plus t.1 u.1) + polynomial (monomial x) (scale t us) =
      (t.2 : R)*monomial x t.1*((u.2 : R)*monomial x u.1 + polynomial (monomial x) us)
    rw [Int.cast_mul,monomial_plus,ih]
    ring

theorem polynomial_multiply (x : Nat → R) (ts us : List Coefficient) :
    polynomial (monomial x) (multiply ts us) =
      polynomial (monomial x) ts * polynomial (monomial x) us := by
  induction ts with
  | nil => simp [multiply,polynomial]
  | cons t ts ih =>
    change polynomial (monomial x) (scale t us ++ multiply ts us) =
      ((t.2 : R)*monomial x t.1 + polynomial (monomial x) ts) * polynomial (monomial x) us
    rw [polynomial_append,polynomial_scale,ih,add_mul]

theorem circuit_expansion (x : Nat → R) (f : Expr) (small : f.width ≤ 4) :
    polynomial (monomial x) (expand f) = circuit x f := by
  induction f with
  | lit c => simp [expand,monomial,polynomial,circuit]
  | var i =>
    have hi : i < 4 := by simpa [Expr.width] using small
    interval_cases i <;> simp [expand,unitPower,polynomial,monomial,circuit]
  | add f g hf hg =>
    rw [expand,polynomial_append,circuit,hf ((Nat.le_max_left _ _).trans small),
      hg ((Nat.le_max_right _ _).trans small)]
  | sub f g hf hg =>
    rw [expand,polynomial_append,polynomial_negative,circuit,hf ((Nat.le_max_left _ _).trans small),
      hg ((Nat.le_max_right _ _).trans small),sub_eq_add_neg]
  | mul f g hf hg =>
    rw [expand,polynomial_multiply,circuit,hf ((Nat.le_max_left _ _).trans small),
      hg ((Nat.le_max_right _ _).trans small)]

end
end Erdos132.FiveColourPacking
#print axioms Erdos132.FiveColourPacking.mass_expand
#print axioms Erdos132.FiveColourPacking.degree_bound
#print axioms Erdos132.FiveColourPacking.circuit_expansion
