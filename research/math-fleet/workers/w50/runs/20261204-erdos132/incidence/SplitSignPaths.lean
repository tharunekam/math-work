import Mathlib

namespace Erdos132.SplitSignPaths

/-- If equal-product steps agree modulo M in both coordinates, their
mixed expression agrees with twice the product modulo M squared. -/
theorem mixed_factor {R : Type*} [CommRing R]
    (M a b c d x y : R) (hp : a*b=c*d)
    (hx : c-a=M*x) (hy : d-b=M*y) :
    a*d+b*c-2*a*b= -(M^2)*(x*y) := by
  calc
    a*d+b*c-2*a*b = -(c-a)*(d-b) := by linear_combination -hp
    _ = -(M^2)*(x*y) := by rw [hx,hy]; ring

/-- Closing any congruent equal-product sequence forces its twice-length
times the common product to be divisible by M squared. -/
theorem cycle_factor {R : Type*} [CommRing R] {m : ℕ}
    (M a b : R) (u v x y : Fin m → R)
    (hp : ∀ i, a*b=u i*v i)
    (hx : ∀ i, u i-a=M*x i) (hy : ∀ i, v i-b=M*y i)
    (sx : ∑ i,u i=0) (sy : ∑ i,v i=0) :
    2*(m:R)*(a*b)=M^2*(∑ i,x i*y i) := by
  classical
  have hterm (i : Fin m) :
      a*v i+b*u i-2*a*b= -(M^2)*(x i*y i) :=
    mixed_factor M a b (u i) (v i) (x i) (y i) (hp i) (hx i) (hy i)
  have hsum : (∑ i,a*v i+b*u i-2*a*b) =
      ∑ i,-(M^2)*(x i*y i) := Finset.sum_congr rfl (fun i _ => hterm i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sx, sy, mul_zero, zero_add, zero_sub,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linear_combination -hsum

/-- A sign class modulo 4q of odd residues has a canonical odd
representative below 2q. Halving it indexes the q sign classes. -/
theorem sign_representative (q a : ℕ) (ha : a<4*q) (odd : a%2=1) :
    (min a (4*q-a))%2=1 ∧ (min a (4*q-a))/2<q := by
  by_cases h : a≤4*q-a
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right (by omega)]
    omega

theorem same_sign_class (q a b : ℕ) (ha : a<4*q) (hb : b<4*q)
    (eq : min a (4*q-a)=min b (4*q-b)) :
    a=b ∨ a+b=4*q := by
  by_cases h : a≤4*q-a <;> by_cases j : b≤4*q-b
  · rw [min_eq_left h,min_eq_left j] at eq
    omega
  · rw [min_eq_left h,min_eq_right (by omega : 4*q-b≤b)] at eq
    omega
  · rw [min_eq_right (by omega : 4*q-a≤a),min_eq_left j] at eq
    omega
  · rw [min_eq_right (by omega : 4*q-a≤a),
      min_eq_right (by omega : 4*q-b≤b)] at eq
    omega

/-- Summing path components of size at most M proves the
uniform edge budget, with no appeal to a geometric graph lemma. -/
theorem component_budget {T : Type*} (S : Finset T) (v e : T → ℕ)
    (M : ℕ) (small : ∀ t∈S, v t≤M)
    (path : ∀ t∈S, e t+1≤v t) :
    M*(∑ t∈S,e t)+(∑ t∈S,v t)≤M*(∑ t∈S,v t) := by
  classical
  calc
    M*(∑ t∈S,e t)+(∑ t∈S,v t) =
        ∑ t∈S,M*e t+v t := by rw [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ ∑ t∈S,M*v t := Finset.sum_le_sum (fun t ht => by
      have h := Nat.mul_le_mul_left M (path t ht)
      rw [Nat.mul_add,Nat.mul_one] at h
      have j := small t ht
      omega)
    _ = M*(∑ t∈S,v t) := by rw [Finset.mul_sum]

/-- With q sign classes, each a path forest with components of
size at most 4q, the total fixed-split edge count obeys
4*edges+n <= 4q*n. Empty classes must also be counted. -/
theorem sign_class_budget (q n : ℕ) (positive : 0<q)
    (e : Fin q → ℕ) (bound : ∀ i, 4*q*e i+n≤4*q*n) :
    4*(∑ i,e i)+n≤4*q*n := by
  classical
  have h : (∑ i : Fin q,4*q*e i+n)≤∑ _i : Fin q,4*q*n :=
    Finset.sum_le_sum (fun i _ => bound i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hh : q*(4*(∑ i,e i)+n)≤q*(4*q*n) := by
    simpa only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  by_contra! bad
  have hb := Nat.mul_lt_mul_of_pos_left bad positive
  omega

end Erdos132.SplitSignPaths

#print axioms Erdos132.SplitSignPaths.mixed_factor
#print axioms Erdos132.SplitSignPaths.cycle_factor
#print axioms Erdos132.SplitSignPaths.sign_representative
#print axioms Erdos132.SplitSignPaths.same_sign_class
#print axioms Erdos132.SplitSignPaths.component_budget
#print axioms Erdos132.SplitSignPaths.sign_class_budget
