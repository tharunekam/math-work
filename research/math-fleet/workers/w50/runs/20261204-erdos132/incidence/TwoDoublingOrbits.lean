import Mathlib

namespace Erdos132.TwoDoublingOrbits

/-- Degree-four distance annihilators lie in a nine-dimensional
polynomial space for a binary quadratic form. -/
theorem annihilator_expansion {F : Type*} [CommRing F]
    (A B C x y s t u v : F) :
    ((A*(x-s)^2+B*(x-s)*(y-t)+C*(y-t)^2)-u) *
      ((A*(x-s)^2+B*(x-s)*(y-t)+C*(y-t)^2)-v) =
    let q := A*x^2+B*x*y+C*y^2
    let l := -(2*A*s+B*t)*x-(B*s+2*C*t)*y
    let k := A*s^2+B*s*t+C*t^2
    q^2+2*q*l+(2*k-u-v)*q+l^2+(2*k-u-v)*l+(k-u)*(k-v) := by
  dsimp
  ring

/-- An evaluation matrix with a nonzero scalar diagonal forces at least
as many basis functions as evaluation sites, over any field. -/
theorem diagonal_evaluation_bound {F : Type*} [Field F] (n m : ℕ)
    (v : Fin n → Fin m → F) (eval : Fin m → Fin n → F)
    (c : F) (hc : c ≠ 0)
    (h : ∀ i k, (∑ j, v i j * eval j k) = if i=k then c else 0) :
    n ≤ m := by
  classical
  let L : (Fin n → F) →ₗ[F] (Fin m → F) :=
    { toFun := fun w j => ∑ i, w i * v i j
      map_add' := by
        intro a b
        ext j
        change (∑ i, (a i+b i)*v i j) = (∑ i, a i*v i j)+(∑ i, b i*v i j)
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        ext j
        change (∑ i, (r*a i)*v i j) = r*(∑ i, a i*v i j)
        simp [mul_assoc, Finset.mul_sum] }
  have hcalc (w : Fin n → F) (k : Fin n) :
      (∑ j, L w j * eval j k) = w k * c := by
    change (∑ j, (∑ i, w i*v i j)*eval j k) = w k*c
    calc
      _ = ∑ j, ∑ i, w i * (v i j * eval j k) := by
        simp only [Finset.sum_mul, mul_assoc]
      _ = ∑ i, ∑ j, w i * (v i j * eval j k) := Finset.sum_comm
      _ = ∑ i, w i * (if i=k then c else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, h]
      _ = w k * c := by simp [mul_ite]
  have hinj : Function.Injective L := by
    intro a b hab
    funext k
    have he : (∑ j, L a j * eval j k) = (∑ j, L b j * eval j k) := by rw [hab]
    rw [hcalc a k,hcalc b k] at he
    exact mul_right_cancel₀ hc he
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    (LinearMap.finrank_le_finrank_of_injective hinj)

/-- A nondegenerate diagonal evaluation on nine basis functions has at
most nine sites. This endpoint does not assume a positive definite norm. -/
theorem nine_basis_bound {F : Type*} [Field F] (n : ℕ)
    (v : Fin n → Fin 9 → F) (eval : Fin 9 → Fin n → F)
    (c : F) (hc : c ≠ 0)
    (h : ∀ i k, (∑ j, v i j * eval j k) = if i=k then c else 0) :
    n ≤ 9 := diagonal_evaluation_bound n 9 v eval c hc h

/-- Three isotropic parallel fibers, or three anisotropic residue
fibers, each of weight at most three, contain at most nine sites. -/
theorem three_fibers_bound (w : Fin 3 → ℕ) (hw : ∀ i, w i ≤ 3) :
    (∑ i, w i) ≤ 9 := by
  calc
    (∑ i, w i) ≤ ∑ _i : Fin 3, (3 : ℕ) := Finset.sum_le_sum (fun i _ => hw i)
    _ = 9 := by decide

end Erdos132.TwoDoublingOrbits
#print axioms Erdos132.TwoDoublingOrbits.annihilator_expansion
#print axioms Erdos132.TwoDoublingOrbits.diagonal_evaluation_bound
#print axioms Erdos132.TwoDoublingOrbits.nine_basis_bound
#print axioms Erdos132.TwoDoublingOrbits.three_fibers_bound
