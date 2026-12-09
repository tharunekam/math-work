import FiveDoubleCoverBaseChange

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- Actual good point support and its nonzero principal scaling
witnesses transport along compatible coefficient-order and field maps. -/
theorem good_point_support_basechange {R K E L B C : Type*}
    [CommRing R] [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra K L]
    [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
    [Algebra B E] [Algebra C L]
    (embedding : E →ₐ[K] L) (inclusion : B →ₐ[R] C)
    (in_field : ∀ z, algebraMap C L (inclusion z) = embedding (algebraMap B E z))
    (P : R[X]) (x y : K) (n : ℕ) (u v : Fin n → B)
    (a b : doubleCover ((P.map (algebraMap R B)).map (algebraMap B E)))
    (points : ∀ j, (v j) ^ 2 = (P.map (algebraMap R B)).eval (u j))
    (units : ∀ j, IsUnit (v j)) (a_nonzero : a ≠ 0) (b_nonzero : b ≠ 0)
    (principal :
      pointIdeal ((P.map (algebraMap R B)).map (algebraMap B E))
        (algebraMap K E x) (algebraMap K E y) * Ideal.span {a} =
      (∏ j : Fin n, pointIdeal ((P.map (algebraMap R B)).map (algebraMap B E))
        (algebraMap B E (u j)) (algebraMap B E (v j))) * Ideal.span {b}) :
    (∀ j, (inclusion (v j)) ^ 2 =
      (P.map (algebraMap R C)).eval (inclusion (u j))) ∧
    (∀ j, IsUnit (inclusion (v j))) ∧
    ∃ a' b' : doubleCover ((P.map (algebraMap R C)).map (algebraMap C L)),
      a' ≠ 0 ∧ b' ≠ 0 ∧
      pointIdeal ((P.map (algebraMap R C)).map (algebraMap C L))
        (algebraMap K L x) (algebraMap K L y) * Ideal.span {a'} =
      (∏ j : Fin n, pointIdeal ((P.map (algebraMap R C)).map (algebraMap C L))
        (algebraMap C L (inclusion (u j))) (algebraMap C L (inclusion (v j)))) *
          Ideal.span {b'} := by
  let PB := P.map (algebraMap R B)
  let PC := P.map (algebraMap R C)
  let PE := PB.map (algebraMap B E)
  let PL := PC.map (algebraMap C L)
  have integral_polynomial : PB.map inclusion.toRingHom = PC := by
    dsimp [PB, PC]
    rw [Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro r
    exact inclusion.commutes r
  have polynomial : PE.map embedding.toRingHom = PL := by
    dsimp [PE, PL, PB, PC]
    rw [Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro r
    change embedding (algebraMap B E (algebraMap R B r)) =
      algebraMap C L (algebraMap R C r)
    rw [← in_field, inclusion.commutes]
  let changeCoefficients := doubleCoverMap embedding.toRingHom PE PL polynomial
  have injective : Function.Injective changeCoefficients :=
    double_cover_map_injective embedding.toRingHom embedding.injective PE PL polynomial
  have mapped_point (s t : E) :
      (pointIdeal PE s t).map changeCoefficients = pointIdeal PL (embedding s) (embedding t) :=
    point_ideal_basechange embedding.toRingHom PE PL polynomial s t
  have mapped_product :
      (∏ j : Fin n, pointIdeal PE (algebraMap B E (u j)) (algebraMap B E (v j))).map
        changeCoefficients =
      ∏ j : Fin n, pointIdeal PL (algebraMap C L (inclusion (u j)))
        (algebraMap C L (inclusion (v j))) := by
    change (Ideal.mapHom changeCoefficients)
      (∏ j : Fin n, pointIdeal PE (algebraMap B E (u j)) (algebraMap B E (v j))) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [mapped_point, ← in_field, ← in_field]
  refine ⟨?_, (fun j => (units j).map inclusion.toRingHom),
    changeCoefficients a, changeCoefficients b, ?_, ?_, ?_⟩
  · intro j
    have mapped := congrArg inclusion (points j)
    simpa only [map_pow, ← eval₂_at_apply, ← eval_map, integral_polynomial] using mapped
  · intro zero
    exact a_nonzero (injective (by simpa only [map_zero] using zero))
  · intro zero
    exact b_nonzero (injective (by simpa only [map_zero] using zero))
  · have mapped := congrArg (Ideal.map changeCoefficients) principal
    simpa only [Ideal.map_mul, mapped_point, mapped_product, embedding.commutes,
      Ideal.map_span, Set.image_singleton] using mapped

#print axioms good_point_support_basechange

end
end BealCM.FiveFibre.GeometricOdd
