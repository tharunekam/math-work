import FiveSplitCurveLocalization
import FiveTorsionIrreducibility

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.LocalizedTorsion
noncomputable section
open IntegralTower GeometricOdd

def torsionMap {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (m : ℕ) : powerTorsion G m →* powerTorsion H m where
  toFun x := ⟨f x.val, by
    change f x.val ^ m = 1
    rw [← map_pow, x.property, map_one]⟩
  map_one' := Subtype.ext f.map_one
  map_mul' x y := Subtype.ext (f.map_mul x y)

/-- A surjective homomorphism with two-torsion kernel induces a
bijection on every odd-order torsion subgroup. -/
theorem odd_torsion_map_bijective {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (surjective : Function.Surjective f)
    (kernel_square : ∀ x, f x = 1 → x ^ 2 = 1)
    (m : ℕ) (odd : Odd m) :
    Function.Bijective (torsionMap f m) := by
  obtain ⟨n, hn⟩ := odd
  have exponent : m = 2 * n + 1 := by omega
  constructor
  · intro x y equal
    have same : f x.val = f y.val := congrArg Subtype.val equal
    let z := x.val / y.val
    have image : f z = 1 := by simp only [z, map_div, same, div_self]
    have square : z ^ 2 = 1 := kernel_square z image
    have power : z ^ m = 1 := by
      simp only [z, div_pow, x.property, y.property, div_self]
    have one : z = 1 := by
      calc
        z = (z ^ 2) ^ n * z := by rw [square]; simp
        _ = z ^ m := by rw [exponent, pow_add, pow_mul, pow_one]
        _ = 1 := power
    exact Subtype.ext (div_eq_one.mp one)
  · intro y
    obtain ⟨x, image⟩ := surjective y.val
    have kernel : f (x ^ m) = 1 := by
      rw [map_pow, image]
      exact y.property
    have square : (x ^ m) ^ 2 = 1 := kernel_square (x ^ m) kernel
    have even : m + 1 = 2 * (n + 1) := by omega
    have power : (x ^ (m + 1)) ^ m = 1 := by
      calc
        (x ^ (m + 1)) ^ m = (x ^ m) ^ (m + 1) := by
          rw [pow_mul, pow_mul, Nat.mul_comm]
        _ = ((x ^ m) ^ 2) ^ (n + 1) := by rw [even, pow_mul]
        _ = 1 := by rw [square, one_pow]
    refine ⟨⟨x ^ (m + 1), power⟩, Subtype.ext ?_⟩
    change f (x ^ (m + 1)) = y.val
    rw [map_pow, image, pow_succ, y.property, one_mul]

def oddTorsionEquiv {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (surjective : Function.Surjective f)
    (kernel_square : ∀ x, f x = 1 → x ^ 2 = 1)
    (m : ℕ) (odd : Odd m) :
    powerTorsion G m ≃* powerTorsion H m :=
  MulEquiv.ofBijective (torsionMap f m)
    (odd_torsion_map_bijective f surjective kernel_square m odd)

/-- Odd torsion on the actual split affine curve and its actual
ordinate localization are canonically identified by extension of ideals. -/
def splitCurveOddTorsionEquiv {k : Type*} [Field k]
    (P : k[X]) [IsDedekindDomain (doubleCover P)]
    (roots : Fin 5 → k) (distinct : Function.Injective roots)
    (factor : P = ∏ j : Fin 5, X - C (roots j))
    (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra (doubleCover P) S]
    [Module.IsTorsionFree (doubleCover P) S] [IsLocalization.Away (ycoord P) S]
    (m : ℕ) (odd : Odd m) :
    powerTorsion (ClassGroup (doubleCover P)) m ≃* powerTorsion (ClassGroup S) m :=
  oddTorsionEquiv (ClassGroup.extendedHom (doubleCover P) S)
    (extension_surjective (doubleCover P) S (Submonoid.powers (ycoord P)))
    (split_curve_kernel_square P roots distinct factor S) m odd

theorem splitCurveOddTorsionEquiv_apply {k : Type*} [Field k]
    (P : k[X]) [IsDedekindDomain (doubleCover P)]
    (roots : Fin 5 → k) (distinct : Function.Injective roots)
    (factor : P = ∏ j : Fin 5, X - C (roots j))
    (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra (doubleCover P) S]
    [Module.IsTorsionFree (doubleCover P) S] [IsLocalization.Away (ycoord P) S]
    (m : ℕ) (odd : Odd m) (x : powerTorsion (ClassGroup (doubleCover P)) m) :
    (splitCurveOddTorsionEquiv P roots distinct factor S m odd x).val =
      ClassGroup.extendedHom (doubleCover P) S x.val := rfl

#print axioms torsionMap
#print axioms odd_torsion_map_bijective
#print axioms oddTorsionEquiv
#print axioms splitCurveOddTorsionEquiv
#print axioms splitCurveOddTorsionEquiv_apply

end
end BealCM.FiveFibre.LocalizedTorsion
