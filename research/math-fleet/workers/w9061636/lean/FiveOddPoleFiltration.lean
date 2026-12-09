import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

open Polynomial
namespace BealCM.FiveFibre.OddPole
noncomputable section

private def weight {R:Type*} [CommRing R] (b:ℕ) (p:R[X]) : ℕ := by
  classical
  exact if p=0 then 0 else b+2*p.natDegree

def pole {R:Type*} [CommRing R] {P:R[X]} (a:QuadraticAlgebra R[X] P 0) : ℕ :=
  (QuadraticAlgebra.norm a).natDegree

/-- Over every coefficient domain, the two coordinates have opposite
pole parity, so the leading coefficients of the norm cannot cancel. -/
theorem pole_formula {R:Type*} [CommRing R] [IsDomain R] (P:R[X]) (hp:P.natDegree=5)
    (a:QuadraticAlgebra R[X] P 0) : pole a=max (weight 0 a.re) (weight 5 a.im) := by
  classical
  have hn:QuadraticAlgebra.norm a=a.re^2-P*a.im^2:=by rw [QuadraticAlgebra.norm_def]; ring
  have hb:P≠0:=by intro e; simp [e] at hp
  rw [pole,hn]
  by_cases hi:a.im=0
  · simp [hi,weight,natDegree_pow]
  by_cases hr:a.re=0
  · simp [hr,hi,weight,natDegree_mul hb (pow_ne_zero _ hi),natDegree_pow,hp]
  have hL:(a.re^2).natDegree=2*a.re.natDegree:=by simp [natDegree_pow]
  have hR:(P*a.im^2).natDegree=5+2*a.im.natDegree:=by
    rw [natDegree_mul hb (pow_ne_zero _ hi),natDegree_pow,hp]; omega
  simp only [weight,if_neg hi,if_neg hr,zero_add]
  rcases lt_or_gt_of_ne (show 2*a.re.natDegree≠5+2*a.im.natDegree by omega) with lt|gt
  · rw [natDegree_sub_eq_right_of_natDegree_lt (by omega),hR,max_eq_right (by omega)]
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by omega),hL,max_eq_left (by omega)]

private theorem coordinate_bound {R:Type*} [CommRing R] [IsDomain R] (p:R[X]) (b m:ℕ) :
    weight b p≤m ↔ ∀j,m<b+2*j→p.coeff j=0 := by
  classical
  by_cases h:p=0
  · simp [h,weight]
  rw [weight,if_neg h]
  constructor
  · intro le j hj
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro H
    by_contra! bad
    exact (leadingCoeff_ne_zero.mpr h) (H p.natDegree bad)

/-- A finite collection of ordinary coefficient cutoffs is exactly a pole
bound, both in characteristic zero and on the special fibre. -/
theorem pole_le_iff {R:Type*} [CommRing R] [IsDomain R] (P:R[X]) (hp:P.natDegree=5)
    (a:QuadraticAlgebra R[X] P 0) (m:ℕ) :
    pole a≤m ↔ (∀j,m<2*j→a.re.coeff j=0) ∧ ∀j,m<5+2*j→a.im.coeff j=0 := by
  rw [pole_formula P hp,max_le_iff,coordinate_bound,coordinate_bound]
  simp only [zero_add]

theorem pole_sub_bound {R:Type*} [CommRing R] [IsDomain R] (P:R[X]) (hp:P.natDegree=5)
    (a b:QuadraticAlgebra R[X] P 0) (m:ℕ) (ha:pole a≤m) (hb:pole b≤m) : pole (a-b)≤m := by
  obtain ⟨ar,ai⟩:=(pole_le_iff P hp a m).mp ha
  obtain ⟨br,bi⟩:=(pole_le_iff P hp b m).mp hb
  apply (pole_le_iff P hp (a-b) m).mpr
  exact ⟨fun j hj=>by simp [ar j hj,br j hj],fun j hj=>by simp [ai j hj,bi j hj]⟩

theorem pole_pow {R:Type*} [CommRing R] [IsDomain R] {P:R[X]}
    (a:QuadraticAlgebra R[X] P 0) (n:ℕ) : pole (a^n)=n*pole a := by
  simp only [pole,map_pow,natDegree_pow]

/-- Keep exactly the coefficients allowed by a prescribed pole order. -/
def cutoff {R:Type*} [CommRing R] (p:R[X]) (b m:ℕ) : R[X] :=
  (Polynomial.toFinsuppIso R).symm (((Polynomial.toFinsuppIso R) p).filter (fun j=>b+2*j≤m))

@[simp] theorem cutoff_coeff {R:Type*} [CommRing R] (p:R[X]) (b m j:ℕ) :
    (cutoff p b m).coeff j=if b+2*j≤m then p.coeff j else 0 := by
  change (Finsupp.filter _ _ j)=_
  rw [Finsupp.filter_apply]
  rfl

def truncate {R:Type*} [CommRing R] {P:R[X]} (a:QuadraticAlgebra R[X] P 0) (m:ℕ) :
    QuadraticAlgebra R[X] P 0 := ⟨cutoff a.re 0 m,cutoff a.im 5 m⟩

theorem bound_truncate {R:Type*} [CommRing R] [IsDomain R] (P:R[X]) (hp:P.natDegree=5)
    (a:QuadraticAlgebra R[X] P 0) (m:ℕ) : pole (truncate a m)≤m := by
  apply (pole_le_iff P hp _ _).mpr
  constructor
  · intro j hj
    change (cutoff a.re 0 m).coeff j=0
    simp [Nat.not_le_of_lt hj]
  · intro j hj
    change (cutoff a.im 5 m).coeff j=0
    simp [Nat.not_le_of_lt hj]

#print axioms pole_le_iff
#print axioms pole_sub_bound
#print axioms pole_pow
#print axioms bound_truncate
end
end BealCM.FiveFibre.OddPole
