import W34FiveTransportCounts

/-!
# Pointwise five-label transport for signed support
-/

open scoped BigOperators

namespace W34FiveTransport

open W34GroupSigned W34FiveTransportAlgebra W34FiveTransportCounts

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

omit [DecidableEq G] in
theorem diffAverage_apply (A : Finset G) (f : G → ℤ) (x : G) :
    diffAverage A f x = ∑ a ∈ A, ∑ b ∈ A, f (x+a-b) := by
  simp only [diffAverage,up,down,sweep,sub_eq_add_neg]

omit [DecidableEq G] in
theorem sumAverage_apply (A : Finset G) (f : G → ℤ) (x : G) :
    sumAverage A f x = ∑ a ∈ A, ∑ b ∈ A, f (a+b-x) := by
  change (∑ a ∈ A, ∑ b ∈ A, f (-(x + -a + -b))) = _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  abel

theorem support_transport_identity {A : Finset G} (hB3 : IsB3 A) (x : G) :
    2*(diffAverage A (indicator (signedSupport A)) x -
      sumAverage A (indicator (signedSupport A)) x) =
      diffAverage A (indicator (doubledImage A)) x -
      sumAverage A (indicator (doubledImage A)) x := by
  let S := indicator (signedSupport A)
  let J := indicator (doubledImage A)
  let c := 2*(A.card : ℤ)-2
  have hf (y : G) : signed A y = 2*S y-J y+c*indicator A y :=
    (signed_eq_fiber A y).trans (signed_fiber_indicator_identity hB3 y)
  have hL : diffAverage A (signed A) x = 2*diffAverage A S x - diffAverage A J x +
      c*diffAverage A (indicator A) x := by
    simp only [diffAverage_apply,hf,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  have hR : sumAverage A (signed A) x = 2*sumAverage A S x - sumAverage A J x +
      c*sumAverage A (indicator A) x := by
    simp only [sumAverage_apply,hf,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [congrFun (diffAverage_signed A) x, congrFun (diffAverage_indicator A) x] at hL
  change 2*(diffAverage A S x - sumAverage A S x) = diffAverage A J x - sumAverage A J x
  linarith only [hL,hR]

theorem signed_support_transport_bounds {A : Finset G} (hB3 : IsB3 A) (x : G) :
    -(3*(A.card : ℤ)) ≤ diffAverage A (indicator (signedSupport A)) x -
      sumAverage A (indicator (signedSupport A)) x ∧
    diffAverage A (indicator (signedSupport A)) x -
      sumAverage A (indicator (signedSupport A)) x ≤ 2*(A.card : ℤ) := by
  have h := support_transport_identity hB3 x
  have hL := diffAverage_doubled_le hB3 x
  have hR := sumAverage_doubled_le hB3 x
  have hpos (y : G) : 0 ≤ indicator (doubledImage A) y := by
    by_cases hy : y ∈ doubledImage A <;> simp [indicator,hy]
  have hnL : 0 ≤ diffAverage A (indicator (doubledImage A)) x := by
    rw [diffAverage_apply]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hpos _))
  have hnR : 0 ≤ sumAverage A (indicator (doubledImage A)) x := by
    rw [sumAverage_apply]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hpos _))
  omega

theorem signed_support_transport {A : Finset G} (hB3 : IsB3 A) (x : G) :
    |(∑ a ∈ A, ∑ b ∈ A, indicator (signedSupport A) (x+a-b)) -
      (∑ a ∈ A, ∑ b ∈ A, indicator (signedSupport A) (a+b-x))| ≤ 3*(A.card : ℤ) := by
  rw [← diffAverage_apply,← sumAverage_apply,abs_le]
  obtain ⟨hl,hu⟩ := signed_support_transport_bounds hB3 x
  exact ⟨hl,by omega⟩

end W34FiveTransport
