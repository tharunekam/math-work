import IntegerOpenHeight
import LocalizedClosedPoints

namespace ProfiniteDomain.Components

open ProfiniteDomain.Decomposition

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On an affine characteristic-zero arithmetic domain of dimension at most one,
every closed point has height exactly one. -/
theorem closed_height_one_of_charZero_dimension_one (C : Type) [CommRing C] [IsDomain C]
    [CharZero C] [Algebra.FiniteType ℤ C] [Ring.KrullDimLE 1 C]
    (P : Ideal C) (hP : P.IsMaximal) : P.height = 1 := by
  have hn : P ≠ ⊥ := by
    rintro rfl
    letI : Finite (C ⧸ (⊥ : Ideal C)) := Arithmetic.finite_closed_residue C ⟨_, hP⟩
    letI : Finite C := Finite.of_equiv _ (RingEquiv.quotientBot C).toEquiv
    exact not_finite C
  apply le_antisymm
  · have h : (P.height : WithBot ℕ∞) ≤ (1 : WithBot ℕ∞) :=
      (Ideal.height_le_ringKrullDim_of_ne_top hP.ne_top).trans
        (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 C))
    exact_mod_cast h
  · exact Order.one_le_iff_ne_zero.mpr (fun h => hn (Ideal.height_eq_zero_iff_eq_bot.mp h))

/-- The global dimension is the common dimension of closed stalks. -/
theorem ringKrullDim_eq_of_uniform_closed_stalks (A : Type) [CommRing A] [Nontrivial A]
    (d : WithBot ℕ∞) (h : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = d) :
    ringKrullDim A = d := by
  have hheight (M : Ideal A) (hM : M.IsMaximal) : (M.height : WithBot ℕ∞) = d := by
    let m : MaximalSpectrum A := ⟨M, hM⟩
    letI : M.IsPrime := hM.isPrime
    exact (IsLocalization.AtPrime.ringKrullDim_eq_height M (Stalk m)).symm.trans (h m)
  refine le_antisymm ((ringKrullDim_le_iff_isMaximal_height_le _).mpr fun M hm => (hheight M hm).le) ?_
  obtain ⟨M,hM⟩ := Ideal.exists_maximal (α := A)
  exact (hheight M hM).symm.le.trans (Ideal.height_le_ringKrullDim_of_ne_top hM.ne_top)

/-- Every nonempty principal open of an affine arithmetic domain with uniform
closed stalk dimension retains that dimension, at every closed point and globally. -/
theorem principal_open_dimension_of_uniform_closed_stalks (A : Type) [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] (d : WithBot ℕ∞)
    (h : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = d) (x : A) (hx : x ≠ 0) :
    (∀ m : MaximalSpectrum (Localization.Away x), ringKrullDim (Stalk m) = d) ∧
      ringKrullDim (Localization.Away x) = d := by
  let B := Localization.Away x
  letI : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
  have hb (m : MaximalSpectrum B) : ringKrullDim (Stalk m) = d :=
    (localizedClosedDimension A x m).trans (h (closedPointsLocalizedEquiv A x m).1)
  exact ⟨hb, ringKrullDim_eq_of_uniform_closed_stalks B d hb⟩

/-- A monic equation over affine d-space over an arithmetic curve has closed
stalk dimension d+1. Monicity makes the algebra both finite and flat over that
polynomial ring, so prime height agrees with contracted prime height. -/
theorem monic_arithmetic_curve_closed_stalk_dimension
    (C : Type) [CommRing C] [IsDomain C] [CharZero C]
    [Algebra.FiniteType ℤ C] [Ring.KrullDimLE 1 C] (d : ℕ)
    (P : Polynomial (MvPolynomial (Fin d) C)) (hP : P.Monic)
    (m : MaximalSpectrum (AdjoinRoot P)) :
    ringKrullDim (Stalk m) = ((d + 1 : ℕ) : WithBot ℕ∞) := by
  let D := MvPolynomial (Fin d) C
  let Q := AdjoinRoot P
  letI : Module.Finite D Q := hP.finite_adjoinRoot
  letI : Module.Free D Q := hP.free_adjoinRoot
  letI : Algebra.HasGoingDown D Q := Algebra.HasGoingDown.of_flat
  letI : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing ℤ C
  letI : IsJacobsonRing ℤ := Arithmetic.int_isJacobsonRing
  letI : IsJacobsonRing C := isJacobsonRing_of_finiteType (A := ℤ) (B := C)
  have hu := height_under_integral_goingDown (A := D) m.asIdeal
  have hd := height_maximal_mvPolynomial_of_base C 1 (closed_height_one_of_charZero_dimension_one C) d
    (m.asIdeal.under D) (Ideal.IsMaximal.under D m.asIdeal)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m.asIdeal (Stalk m), hu, hd]
  norm_cast <;> simp [add_comm]

private theorem finiteType_change_integer_algebra {A : Type} [CommRing A] {a b : Algebra ℤ A}
    (h : @Algebra.FiniteType ℤ A _ _ a) : @Algebra.FiniteType ℤ A _ _ b :=
  (Subsingleton.elim a b) ▸ h

/-- A monic domain model over O_K[1/s] has dimension d+1 globally, at every
closed stalk, and globally and at every closed stalk of every nonempty principal open. -/
theorem number_ring_monic_quotient_dimensions (K : Type) [Field K] [NumberField K]
    (s : ℤ) (hs : s ≠ 0) (d : ℕ)
    (P : Polynomial (MvPolynomial (Fin d) (Localization.Away (s : NumberField.RingOfIntegers K))))
    (hP : P.Monic)
    [IsDomain (AdjoinRoot P)] :
    let Q := AdjoinRoot P
    let D : WithBot ℕ∞ := (d+1 : ℕ)
    (∀ m : MaximalSpectrum Q, ringKrullDim (Stalk m) = D) ∧ ringKrullDim Q = D ∧
      ∀ x : Q, x ≠ 0 → (∀ m : MaximalSpectrum (Localization.Away x), ringKrullDim (Stalk m) = D) ∧
        ringKrullDim (Localization.Away x) = D := by
  let O := NumberField.RingOfIntegers K
  let C := Localization.Away (s : O)
  let B := MvPolynomial (Fin d) C
  let Q := AdjoinRoot P
  let D : WithBot ℕ∞ := (d+1 : ℕ)
  have hr := powers_le_nonZeroDivisors_of_noZeroDivisors (Int.cast_ne_zero.mpr hs : (s : O) ≠ 0)
  letI : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C hr
  letI : IsDedekindDomain C := IsLocalization.isDedekindDomain O hr C
  letI : CharZero C := charZero_of_injective_ringHom (IsLocalization.injective C hr)
  have hftC : Algebra.FiniteType ℤ C := Algebra.FiniteType.trans (S := O) inferInstance inferInstance
  have hftB : Algebra.FiniteType ℤ B := Algebra.FiniteType.trans (S := C) hftC inferInstance
  letI : Module.Finite B Q := hP.finite_adjoinRoot
  have hftQ : Algebra.FiniteType ℤ Q := Algebra.FiniteType.trans (S := B) hftB inferInstance
  have hcl (m : MaximalSpectrum Q) : ringKrullDim (Stalk m) = D :=
    @monic_arithmetic_curve_closed_stalk_dimension C _ _ _ (finiteType_change_integer_algebra hftC)
      _ d P hP m
  exact ⟨hcl, ringKrullDim_eq_of_uniform_closed_stalks Q D hcl, fun x hx =>
    @principal_open_dimension_of_uniform_closed_stalks Q _ _ (finiteType_change_integer_algebra hftQ)
      D hcl x hx⟩

/-- An isomorphism of nonempty principal opens identifies global dimensions
when the two ambient domains have uniform closed stalk dimension. -/
theorem dimension_eq_of_common_principal_open {A B : Type} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B]
    (a : A) (ha : a ≠ 0) (b : B) (hb : b ≠ 0) (e : Localization.Away a ≃+* Localization.Away b)
    (hdA : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = ringKrullDim A)
    (d : WithBot ℕ∞) (hdB : ∀ m : MaximalSpectrum B, ringKrullDim (Stalk m) = d) :
    ringKrullDim A = d :=
  (principal_open_dimension_of_uniform_closed_stalks A _ hdA a ha).2.symm.trans
    ((ringKrullDim_eq_of_ringEquiv e).trans
      (principal_open_dimension_of_uniform_closed_stalks B d hdB b hb).2)

end ProfiniteDomain.Components
