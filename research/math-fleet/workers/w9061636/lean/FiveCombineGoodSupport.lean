import FiveGoodPointFamily

open Polynomial
open scoped BigOperators

namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- Concatenate individual good representatives and multiply their
nonzero principal scaling witnesses over the same coefficient order. -/
theorem combine_good_point_support {C L ι : Type*}
    [CommRing C] [Field L] [Fintype ι]
    (P : C[X]) (f : C →+* L) [IsDomain (doubleCover (P.map f))]
    (x y : ι → L)
    (point_support : ∀ j : ι,
      ∃ (n : ℕ) (u v : Fin n → C) (a b : doubleCover (P.map f)),
        (∀ i, (v i) ^ 2 = P.eval (u i)) ∧
        (∀ i, IsUnit (v i)) ∧ a ≠ 0 ∧ b ≠ 0 ∧
        pointIdeal (P.map f) (x j) (y j) * Ideal.span {a} =
          (∏ i, pointIdeal (P.map f) (f (u i)) (f (v i))) * Ideal.span {b}) :
    ∃ (n : ℕ) (u v : Fin n → C) (a b : doubleCover (P.map f)),
      (∀ i, (v i) ^ 2 = P.eval (u i)) ∧
      (∀ i, IsUnit (v i)) ∧ a ≠ 0 ∧ b ≠ 0 ∧
      (∏ j, pointIdeal (P.map f) (x j) (y j)) * Ideal.span {a} =
        (∏ i, pointIdeal (P.map f) (f (u i)) (f (v i))) * Ideal.span {b} := by
  classical
  let PL := P.map f
  choose n U V a b points units an bn principal using point_support
  let count := Fintype.card (Sigma (fun j : ι => Fin (n j)))
  let e : Fin count ≃ Sigma (fun j : ι => Fin (n j)) :=
    Fintype.equivOfCardEq (by simp [count])
  have total :
      (∏ j : ι, pointIdeal PL (x j) (y j)) *
        Ideal.span {∏ j : ι, a j} =
      (∏ j : ι, ∏ l : Fin (n j), pointIdeal PL (f (U j l)) (f (V j l))) *
        Ideal.span {∏ j : ι, b j} := by
    calc
      _ = ∏ j : ι, pointIdeal PL (x j) (y j) *
          Ideal.span {a j} := by rw [Finset.prod_mul_distrib, Ideal.prod_span_singleton]
      _ = ∏ j : ι, (∏ l : Fin (n j), pointIdeal PL (f (U j l)) (f (V j l))) *
          Ideal.span {b j} := Finset.prod_congr rfl (fun j _ => principal j)
      _ = _ := by rw [Finset.prod_mul_distrib, Ideal.prod_span_singleton]
  refine ⟨count, (fun j => U (e j).1 (e j).2), (fun j => V (e j).1 (e j).2),
    ∏ j : ι, a j, ∏ j : ι, b j,
    (fun j => points (e j).1 (e j).2), (fun j => units (e j).1 (e j).2),
    Finset.prod_ne_zero_iff.mpr (fun j _ => an j),
    Finset.prod_ne_zero_iff.mpr (fun j _ => bn j), ?_⟩
  have flattened :
      (∏ j : Fin count, pointIdeal PL
        (f (U (e j).1 (e j).2)) (f (V (e j).1 (e j).2))) =
      ∏ j : ι, ∏ l : Fin (n j), pointIdeal PL (f (U j l)) (f (V j l)) := by
    calc
      _ = ∏ j : Sigma (fun j : ι => Fin (n j)),
          pointIdeal PL (f (U j.1 j.2)) (f (V j.1 j.2)) :=
        Fintype.prod_equiv e _ _ (fun _ => rfl)
      _ = _ := by rw [Fintype.prod_sigma]
  rw [flattened]
  exact total


#print axioms combine_good_point_support

end
end BealCM.FiveFibre.GeometricOdd
