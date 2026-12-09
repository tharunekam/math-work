import FiveRegisteredCommonOpenActions
import FiveRegisteredResidueMap
import FiveActualClosedReduction
import FiveSemilinearReductionSquare

open Polynomial

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
open GeometricOdd InertiaSupport CommonOpen

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The registered coefficient lifts produce both complete reduction
squares on the actual Frey common-open ring. The closed coefficient
field may be enlarged, including to an algebraic closure. -/
theorem registered_common_open_reduction_squares (y k : ℤ)
    (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    (i : ℤ_[5]) (hi : i ^ 2 = -1)
    {B E κ : Type*} [CommRing B] [IsDomain B] [Field E] [Field κ] [CharP κ 5]
    (jA : BinaryRing (-12 * (y : ℤ_[5])) →+* B) (jB : B →+* E)
    (injectiveA : Function.Injective jA) (injectiveB : Function.Injective jB)
    (red : B →+* κ)
    (σT σQ : B ≃+* B) (T Q : E ≃+* E)
    (integralT : ∀ b, T (jB b) = jB (σT b))
    (integralQ : ∀ b, Q (jB b) = jB (σQ b))
    (originalT : ∀ a, σT (jA a) = jA (wildAutomorphism (-12 * (y : ℤ_[5])) a))
    (originalQ : ∀ a, σQ (jA a) =
      jA (tameAutomorphism (-12 * (y : ℤ_[5])) i hi a))
    (inertiaT : ∀ b, red (σT b) = red b)
    (inertiaQ : ∀ b, red (σQ b) = red b)
    (m n : ℕ) (positiveT : 0 < m) (positiveQ : 0 < n)
    (orderT : T ^ m = 1) (orderQ : Q ^ n = 1) :
    let a := -12 * (y : ℤ_[5])
    let R := BinaryRing a
    let lambda := zetaB a - 1
    let P := sextic (k : E) (-12 * (y : E))
    letI : IsDomain (doubleCover P) :=
      registered_original_curve_domain y k hc (jB.comp jA) (injectiveB.comp injectiveA)
    let F := FractionRing (doubleCover P)
    let g := algebraMap (doubleCover P) F
    let c := curveConstants (F := F) P
    letI : Algebra E F := c.toAlgebra
    let f := c.comp jB
    let h := f.comp jA
    let U := g (xcoord P)
    let W := g (ycoord P)
    ∃ (r₀ : R) (A : Rˣ) (V : Fin 4 → Rˣ),
      let x := (U - h r₀) / h (lambda * betaB a)
      let v := W / h (eta a ^ 5 * betaB a ^ 3)
      let L : Bˣ := Units.map jA (oddScale A V)
      let X := f (L : B) / x
      let Y := f (L : B) ^ 2 * v / x ^ 3
      let M := (oddBranch lambda A V).map jA
      M.map red = Polynomial.X ^ 5 - Polynomial.X ∧
      Y ^ 2 = (M.map f).eval X ∧ Y ≠ 0 ∧ Transcendental E X ∧
      ∃ (q : openChart f X Y →+* closedOpen κ)
        (χT χQ : openChart f X Y ≃+* openChart f X Y) (ΦT ΦQ : F ≃+* F),
        (Function.Surjective red → Function.Surjective q) ∧
        (∀ b, q (coefficientMap f X Y b) =
          coefficientMap (closedConstants κ) (closedX κ) (closedY κ) (red b)) ∧
        q (abscissa f X Y) =
          abscissa (closedConstants κ) (closedX κ) (closedY κ) ∧
        q ⟨Y, ordinate_mem f X Y⟩ = ⟨closedY κ,
          ordinate_mem (closedConstants κ) (closedX κ) (closedY κ)⟩ ∧
        (∀ e, ΦT (c e) = c (T e)) ∧ (∀ e, ΦQ (c e) = c (Q e)) ∧
        ΦT U = U ∧ ΦT W = W ∧ ΦQ U = U ∧ ΦQ W = W ∧
        ΦT ^ m = 1 ∧ ΦQ ^ n = 1 ∧
        (∀ s, ((χT s : openChart f X Y) : F) = ΦT s) ∧
        (∀ s, ((χQ s : openChart f X Y) : F) = ΦQ s) ∧
        q.comp χT.toRingHom = (conjugatedWildOpen κ).toRingHom.comp q ∧
        ∃ square : (-red (jA (constant a i))) ^ 2 = -1,
          q.comp χQ.toRingHom =
            (conjugatedTameOpen κ (-red (jA (constant a i))) square).toRingHom.comp q := by
  let a := -12 * (y : ℤ_[5])
  let R := BinaryRing a
  haveI : IsDomain R := registered_integral_domain y hc
  let lambda := zetaB a - 1
  let P := sextic (k : E) (-12 * (y : E))
  haveI : IsDomain (doubleCover P) :=
    registered_original_curve_domain y k hc (jB.comp jA) (injectiveB.comp injectiveA)
  let F := FractionRing (doubleCover P)
  let g := algebraMap (doubleCover P) F
  let c := curveConstants (F := F) P
  letI : Algebra E F := c.toAlgebra
  let f := c.comp jB
  let h := f.comp jA
  let U := g (xcoord P)
  let W := g (ycoord P)
  obtain ⟨r₀, A, V, closed, residueL, residueD, equation, nonzero, transcendental,
    ΦT, ΦQ, fieldT, fieldQ, fixTU, fixTW, fixQU, fixQW, finiteT, finiteQ,
    DT, DQ, χT, χQ, denominatorT, denominatorQ, restrictionT, restrictionQ,
    actionTX, actionTY, actionQX, actionQY⟩ :=
    registered_common_open_actions y k hc i hi jA jB injectiveA injectiveB
      σT σQ T Q integralT integralQ originalT originalQ
      m n positiveT positiveQ orderT orderQ
  let x := (U - h r₀) / h (lambda * betaB a)
  let v := W / h (eta a ^ 5 * betaB a ^ 3)
  let L : Bˣ := Units.map jA (oddScale A V)
  let z : Bˣ := Units.map jA (zetaBUnit a)
  let t : Bˣ := Units.map jA (constantSqrtUnit a i hi)
  let d : Bˣ := Units.map jA (V 0)
  let X := f (L : B) / x
  let Y := f (L : B) ^ 2 * v / x ^ 3
  let M := (oddBranch lambda A V).map jA
  have reduced : M.map red = Polynomial.X ^ 5 - Polynomial.X :=
    registered_odd_reduction y hc jA red (oddBranch lambda A V) closed
  have degree : M.natDegree = 5 :=
    ((oddBranch_monic lambda A V).natDegree_map jA).trans
      (oddBranch_degree lambda A V)
  have faithful : Function.Injective (fun H : B[X] => (H.map f).eval X) :=
    embedded_polynomial_injective jB injectiveB X transcendental
  obtain ⟨q, onto, coefficients, reduceX, reduceY⟩ :=
    actual_closed_coefficient_map red M degree reduced f X Y equation nonzero faithful
  have factor := registered_map_to_characteristic_five y hc (red.comp jA)
  have redz : red (z : B) = 1 := by
    change (red.comp jA) (zetaB a) = 1
    rw [factor]
    simp only [RingHom.comp_apply, residue_zeta, map_one]
  have redL : red (L : B) = -1 := by
    change (red.comp jA) (oddScale A V : R) = -1
    rw [factor]
    change primeScalar (CharP.cast_eq_zero κ 5)
      (residue a (oddScale A V : R)) = -1
    rw [residueL, map_neg, map_one]
  have redd : red (d : B) = 1 := by
    change (red.comp jA) (V 0 : R) = 1
    rw [factor]
    change primeScalar (CharP.cast_eq_zero κ 5) (residue a (V 0 : R)) = 1
    rw [residueD, map_one]
  have square : (t : B) ^ 2 = -1 := by
    change jA (constant a i) ^ 2 = -1
    rw [← map_pow, constant_neg_one a i hi, map_neg, map_one]
  have coefficientT (b : B) : ΦT (f b) = f (σT b) := by
    change ΦT (c (jB b)) = c (jB (σT b))
    rw [fieldT, integralT]
  have coefficientQ (b : B) : ΦQ (f b) = f (σQ b) := by
    change ΦQ (c (jB b)) = c (jB (σQ b))
    rw [fieldQ, integralQ]
  have wild_square := wild_reduction_square f red X Y nonzero σT ΦT coefficientT
    inertiaT z L d redz redL redd DT χT restrictionT denominatorT actionTX actionTY
    q coefficients reduceX reduceY
  have tame_square := tame_reduction_square f red X Y nonzero σQ ΦQ coefficientQ
    inertiaQ z t L square redz redL DQ χQ restrictionQ denominatorQ actionQX actionQY
    q coefficients reduceX reduceY
  have residual_square : (-red (jA (constant a i))) ^ 2 = -1 := by
    change (-red (t : B)) ^ 2 = -1
    rw [neg_sq, ← map_pow, square, map_neg, map_one]
  exact ⟨r₀, A, V, reduced, equation, nonzero, transcendental, q, χT, χQ, ΦT, ΦQ,
    onto, coefficients, reduceX, reduceY, fieldT, fieldQ, fixTU, fixTW, fixQU, fixQW,
    finiteT, finiteQ, restrictionT, restrictionQ, wild_square, residual_square, tame_square⟩

#print axioms registered_common_open_reduction_squares

end
end BealCM.FiveFibre.IntegralTower
