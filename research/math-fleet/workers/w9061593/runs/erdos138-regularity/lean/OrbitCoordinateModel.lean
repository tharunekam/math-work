import OrbitComplexCS

namespace E138Regularity.Higher

open Lean.Grind Std

/-- Cartesian coordinates and conjugation on a commutative coefficient
ring. These equations are satisfied by ordinary complex numbers over ℝ. -/
structure OrbitCoordinateModel (C R : Type) [CommSemiring C] [CommRing R] where
  pair : C → R × R
  star : C → C
  zero_pair : pair 0 = (0,0)
  add_pair : ∀ z w, pair (z+w) = ((pair z).1+(pair w).1,(pair z).2+(pair w).2)
  mul_pair : ∀ z w, pair (z*w) = (orbitProductRe (pair z) (pair w), orbitProductIm (pair z) (pair w))
  star_pair : ∀ z, pair (star z) = ((pair z).1,-(pair z).2)
  star_zero : star 0=0
  star_add : ∀ z w, star (z+w)=star z+star w
  star_mul : ∀ z w, star (z*w)=star z*star w
  star_invol : ∀ z, star (star z)=z

namespace OrbitCoordinateModel

variable {C R : Type} [CommSemiring C] [CommRing R] (m : OrbitCoordinateModel C R)

def normSq (z : C) := orbitNormSq (m.pair z)

theorem pair_sum {I : Type} (xs : List I) (f : I → C) :
    m.pair (orbitSum xs f) = (orbitSum xs (fun i => (m.pair (f i)).1),
      orbitSum xs (fun i => (m.pair (f i)).2)) := by
  induction xs with
  | nil => exact m.zero_pair
  | cons x xs ih =>
    change m.pair (f x+orbitSum xs f) =
      ((m.pair (f x)).1+orbitSum xs (fun i => (m.pair (f i)).1),
       (m.pair (f x)).2+orbitSum xs (fun i => (m.pair (f i)).2))
    rw [m.add_pair,ih]

theorem star_mul_re (z : C) : (m.pair (m.star z*z)).1=m.normSq z := by
  rw [m.mul_pair,m.star_pair]
  dsimp [normSq,orbitNormSq,orbitProductRe]
  grind

theorem normSq_sum {I : Type} (xs : List I) (f : I → C) :
    orbitSum xs (fun i => m.normSq (f i)) =
      (m.pair (orbitSum xs (fun i => m.star (f i)*f i))).1 := by
  rw [m.pair_sum]
  simp only [m.star_mul_re]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem normSq_nonneg (z : C) : 0 ≤ m.normSq z := by
  have hr : 0 ≤ (m.pair z).1^2 := OrderedRing.sq_nonneg
  have hi : 0 ≤ (m.pair z).2^2 := OrderedRing.sq_nonneg
  dsimp [normSq,orbitNormSq]
  grind

theorem complex_cs {I : Type} (xs : List I) (f g : I → C) :
    m.normSq (orbitSum xs (fun i => f i*g i)) ≤
      orbitSum xs (fun i => m.normSq (f i)) * orbitSum xs (fun i => m.normSq (g i)) := by
  unfold normSq
  rw [m.pair_sum]
  simp only [m.mul_pair]
  exact finite_complex_cauchy_schwarz xs (fun i => m.pair (f i)) (fun i => m.pair (g i))

theorem sum_nonneg {I : Type} (xs : List I) (f : I → C) :
    0 ≤ orbitSum xs (fun i => m.normSq (f i)) := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    change 0 ≤ m.normSq (f x) + orbitSum xs (fun i => m.normSq (f i))
    have h := OrderedAdd.add_le_add (m.normSq_nonneg (f x)) ih
    simpa only [Semiring.add_zero] using h

end OrbitCoordinateModel
end E138Regularity.Higher
