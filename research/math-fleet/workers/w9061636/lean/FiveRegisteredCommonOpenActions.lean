import FiveRegisteredReciprocalFunctions
import FiveSemilinearOpenActions

open Polynomial
namespace BealCM.FiveFibre.IntegralTower
noncomputable section
open GeometricOdd InertiaSupport CommonOpen
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def zetaBUnit {R : Type*} [CommRing R] (a : R) : (BinaryRing a)ˣ where
  val := zetaB a
  inv := zetaB a ^ 4
  val_inv := by
    calc
      _ = zetaB a ^ 5 := by ring
      _ = 1 := zetaB_fifth a
  inv_val := by
    calc
      _ = zetaB a ^ 5 := by ring
      _ = 1 := zetaB_fifth a

def constantSqrtUnit {R : Type*} [CommRing R] (a i : R) (square : i ^ 2 = -1) :
    (BinaryRing a)ˣ where
  val := constant a i
  inv := -constant a i
  val_inv := by linear_combination -(constant_neg_one a i square)
  inv_val := by linear_combination -(constant_neg_one a i square)

/-- Coefficient-compatible lifts of the registered generators induce
actual automorphisms of one common-open model inside the original Frey
function field. Every displayed rational action comes from those lifts. -/
theorem registered_common_open_actions (y k : ℤ)
    (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    (i : ℤ_[5]) (hi : i ^ 2 = -1)
    {B E : Type*} [CommRing B] [Field E]
    (jA : BinaryRing (-12 * (y : ℤ_[5])) →+* B) (jB : B →+* E)
    (injectiveA : Function.Injective jA) (injectiveB : Function.Injective jB)
    (σT σQ : B ≃+* B) (T Q : E ≃+* E)
    (integralT : ∀ b, T (jB b) = jB (σT b))
    (integralQ : ∀ b, Q (jB b) = jB (σQ b))
    (originalT : ∀ a, σT (jA a) = jA (wildAutomorphism (-12 * (y : ℤ_[5])) a))
    (originalQ : ∀ a, σQ (jA a) = jA (tameAutomorphism (-12 * (y : ℤ_[5])) i hi a))
    (m n : ℕ) (positiveT : 0 < m) (positiveQ : 0 < n)
    (orderT : T ^ m = 1) (orderQ : Q ^ n = 1) :
    let a := -12 * (y : ℤ_[5])
    let R := BinaryRing a
    let lambda := zetaB a - 1
    let b := betaB a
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
      (oddBranch lambda A V).map (residue a) = X ^ 5 - X ∧
      residue a (oddScale A V : R) = -1 ∧ residue a (V 0 : R) = 1 ∧
      let x := (U - h r₀) / h (lambda * b)
      let v := W / h (eta a ^ 5 * b ^ 3)
      let L : Bˣ := Units.map jA (oddScale A V)
      let z : Bˣ := Units.map jA (zetaBUnit a)
      let t : Bˣ := Units.map jA (constantSqrtUnit a i hi)
      let d : Bˣ := Units.map jA (V 0)
      let X := f (L : B) / x
      let Y := f (L : B) ^ 2 * v / x ^ 3
      Y ^ 2 = (((oddBranch lambda A V).map jA).map f).eval X ∧
      Y ≠ 0 ∧ Transcendental E X ∧
      ∃ ΦT ΦQ : F ≃+* F,
        (∀ e, ΦT (c e) = c (T e)) ∧ (∀ e, ΦQ (c e) = c (Q e)) ∧
        ΦT U = U ∧ ΦT W = W ∧ ΦQ U = U ∧ ΦQ W = W ∧
        ΦT ^ m = 1 ∧ ΦQ ^ n = 1 ∧
        ∃ (DT DQ : (openChart f X Y)ˣ)
          (χT χQ : openChart f X Y ≃+* openChart f X Y),
          ((DT : openChart f X Y) : F) = f (L : B) - f (d : B) * X ∧
          ((DQ : openChart f X Y) : F) = f (L : B) ∧
          (∀ s, ((χT s : openChart f X Y) : F) = ΦT s) ∧
          (∀ s, ((χQ s : openChart f X Y) : F) = ΦQ s) ∧
          ΦT X = f (z * Units.map σT.toRingHom L : Bˣ) * X /
            ((DT : openChart f X Y) : F) ∧
          ΦT Y = f ((Units.map σT.toRingHom L) ^ 2 * L : Bˣ) * Y /
            ((DT : openChart f X Y) : F) ^ 3 ∧
          ΦQ X = f (-(z ^ 4 * Units.map σQ.toRingHom L) : Bˣ) * X /
            ((DQ : openChart f X Y) : F) ∧
          ΦQ Y = f (t * z ^ 2 * (Units.map σQ.toRingHom L) ^ 2 * L : Bˣ) * Y /
            ((DQ : openChart f X Y) : F) ^ 3 := by
  let a := -12 * (y : ℤ_[5])
  let R := BinaryRing a
  let lambda := zetaB a - 1
  let b := betaB a
  let P := sextic (k : E) (-12 * (y : E))
  have injective : Function.Injective (jB.comp jA) := injectiveB.comp injectiveA
  haveI : IsDomain (doubleCover P) :=
    registered_original_curve_domain y k hc (jB.comp jA) injective
  let F := FractionRing (doubleCover P)
  let g := algebraMap (doubleCover P) F
  let c := curveConstants (F := F) P
  letI : Algebra E F := c.toAlgebra
  let f := c.comp jB
  let h := f.comp jA
  let U := g (xcoord P)
  let W := g (ycoord P)
  obtain ⟨s, r, D, bi, A, V, inverse, differences, zeroD, valueA, valueV,
    wild_root, tame_root, closed, residueL, residueD, pole, equation, x_nonzero, v_nonzero,
    Y_nonzero, transcendental⟩ :=
      registered_reciprocal_model y k hc i hi (jB.comp jA) injective
  let x := (U - h (r 0)) / h (lambda * b)
  let v := W / h (eta a ^ 5 * b ^ 3)
  let L : Bˣ := Units.map jA (oddScale A V)
  let z : Bˣ := Units.map jA (zetaBUnit a)
  let t : Bˣ := Units.map jA (constantSqrtUnit a i hi)
  let d : Bˣ := Units.map jA (V 0)
  let X := f (L : B) / x
  let Y := f (L : B) ^ 2 * v / x ^ 3
  obtain ⟨ΦT, fieldT, fixTU, fixTW, finiteT⟩ :=
    registered_function_field_action y k hc (jB.comp jA) injective T m orderT
  obtain ⟨ΦQ, fieldQ, fixQU, fixQW, finiteQ⟩ :=
    registered_function_field_action y k hc (jB.comp jA) injective Q n orderQ
  have coefficientT (v : B) : ΦT (f v) = f (σT v) := by
    change ΦT (c (jB v)) = c (jB (σT v))
    rw [fieldT, integralT]
  have coefficientQ (v : B) : ΦQ (f v) = f (σQ v) := by
    change ΦQ (c (jB v)) = c (jB (σQ v))
    rw [fieldQ, integralQ]
  have radicalT (v : R) : ΦT (h v) = h (wildAutomorphism a v) := by
    change ΦT (f (jA v)) = f (jA (wildAutomorphism a v))
    rw [coefficientT, originalT]
  have radicalQ (v : R) : ΦQ (h v) = h (tameAutomorphism a i hi v) := by
    change ΦQ (f (jA v)) = f (jA (tameAutomorphism a i hi v))
    rw [coefficientQ, originalQ]
  obtain ⟨scaleT, centreT, ordinateT, scaleQ, centreQ, ordinateQ⟩ :=
    chosen_pointed_scales a i hi (r 0) (r 1) (D 1) bi
      wild_root tame_root (differences 1) inverse
  have abscissa_scale : h (lambda * b) ≠ 0 := by
    intro zero
    apply x_nonzero
    change (U - h (r 0)) / h (lambda * b) = 0
    rw [zero, div_zero]
  have ordinate_scale : h (eta a ^ 5 * b ^ 3) ≠ 0 := by
    intro zero
    apply v_nonzero
    change W / h (eta a ^ 5 * b ^ 3) = 0
    rw [zero, div_zero]
  obtain ⟨pointedTX, pointedTY⟩ := mapped_pointed_action h (wildAutomorphism a)
    ΦT radicalT U W fixTU fixTW (r 0) (lambda * b) (eta a ^ 5 * b ^ 3)
    (zetaB a ^ 4) (zetaB a ^ 2) (D 1 * bi) abscissa_scale ordinate_scale
    scaleT centreT ordinateT
  obtain ⟨pointedQX, pointedQY⟩ := mapped_pointed_action h (tameAutomorphism a i hi)
    ΦQ radicalQ U W fixQU fixQW (r 0) (lambda * b) (eta a ^ 5 * b ^ 3)
    (-zetaB a) (-constant a i) 0 abscissa_scale ordinate_scale
    scaleQ centreQ ordinateQ
  have wild_x : ΦT x = f (z : B) ^ 4 * (x - f (d : B)) := by
    change ΦT x = h (zetaB a) ^ 4 * (x - h (V 0 : R))
    simpa only [map_pow, ← valueV 0] using pointedTX
  have wild_y : ΦT v = f (z : B) ^ 2 * v := by
    change ΦT v = h (zetaB a) ^ 2 * v
    simpa only [map_pow] using pointedTY
  have tame_x : ΦQ x = -f (z : B) * x := by
    change ΦQ x = -h (zetaB a) * x
    simpa only [map_neg, map_zero, sub_zero] using pointedQX
  have tame_y : ΦQ v = -f (t : B) * v := by
    change ΦQ v = -h (constant a i) * v
    simpa only [map_neg] using pointedQY
  have fifth : (z : B) ^ 5 = 1 := by
    change jA (zetaB a) ^ 5 = 1
    rw [← map_pow, zetaB_fifth, map_one]
  have branch_pole : (d : B) * jA (oddRoots lambda A V 1) = (L : B) := by
    change jA (V 0 : R) * jA (oddRoots lambda A V 1) = jA (oddScale A V : R)
    rw [← map_mul, valueV 0, pole]
  have branch_equation : Y ^ 2 =
      ∏ j : Fin 5, X - f (jA (oddRoots lambda A V j)) := by
    simpa only [oddBranch, map_prod, Polynomial.map_sub, map_X, map_C,
      eval_prod, eval_sub, eval_X, eval_C] using equation
  obtain ⟨DT, χT, denominatorT, restrictionT, actionTX, actionTY⟩ :=
    reciprocal_wild_action f σT ΦT coefficientT z L d
      (fun j => jA (oddRoots lambda A V j)) fifth branch_pole x v
      x_nonzero v_nonzero wild_x wild_y branch_equation m positiveT finiteT
  obtain ⟨DQ, χQ, denominatorQ, restrictionQ, actionQX, actionQY⟩ :=
    reciprocal_tame_action f σQ ΦQ coefficientQ z t L fifth x v
      x_nonzero v_nonzero tame_x tame_y n positiveQ finiteQ
  refine ⟨r 0, A, V, closed, residueL, residueD, ?_, Y_nonzero, transcendental, ΦT, ΦQ,
    fieldT, fieldQ, fixTU, fixTW, fixQU, fixQW, finiteT, finiteQ, DT, DQ, χT, χQ,
    denominatorT, denominatorQ, restrictionT, restrictionQ,
    actionTX, actionTY, actionQX, actionQY⟩
  simpa only [Polynomial.map_map] using equation

#print axioms zetaBUnit
#print axioms constantSqrtUnit
#print axioms registered_common_open_actions
end
end BealCM.FiveFibre.IntegralTower
