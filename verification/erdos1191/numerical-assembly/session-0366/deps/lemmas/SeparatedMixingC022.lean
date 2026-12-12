import lemmas.WeightedSidonCollisionC022
import lemmas.ShortGapBudgetC022
import lemmas.CloseScaleBudgetC022

/-!
# A finite separated mixed-weight criterion

Session `sess-20261210-0111-c022`. This is the finite counting step from
(38)–(39) to (40)–(41) in the polarized argument of session 9c42, building
on W96, session 3727 and e7c4. It gives an explicit sufficient inequality
in the low and remote statistics, without an assumed mixed-weight estimate.
No analytic profile, normalized horizon transfer or asymptotic contradiction
is inferred from the finite theorem alone.
-/

namespace SeparatedMixingC022

open Finset WeightedSidonCollisionC022

/-- Increasing low pairs participating in at least one mixed edge. -/
def participating (J P : Finset ℕ) (R : ℕ → Finset ℕ) (K : ℕ) : Finset Pair :=
  WeightedMixedDegreeC022.active (incPairs P) (remoteGaps J R)
    (fun p => p.2 - p.1) K

/-- Participating pairs whose second endpoint exceeds A times the first. -/
def separated (J P : Finset ℕ) (R : ℕ → Finset ℕ) (K A : ℕ) : Finset Pair :=
  (participating J P R K).filter fun p => A * p.1 < p.2

/-- Total product weight of the retained, separated low pairs. -/
def mass (J P : Finset ℕ) (R : ℕ → Finset ℕ) (w : ℕ → ℕ) (K A : ℕ) : ℕ :=
  ∑ p ∈ separated J P R K A, pairWeight w p

/-- Scalar budget for retaining X product weight. The radius, remote
population, low second moment, pointwise cap, low total and forward-neighborhood
cap are respectively K, n, V, U, W and D. No mixed-edge term occurs here. -/
def budget (q K n V U W D X : ℕ) : ℕ :=
  2*q * (2*K*(W*D + X) + K*V + (n+K)*(K*U^2)) + q*V*n

/-- The retained-mass coefficient is exactly 4qK. -/
theorem budget_eq (q K n V U W D X : ℕ) :
    budget q K n V U W D X =
      q * ((n + 2*K)*V + 2*(n+K)*K*U^2 + 4*K*(W*D + X)) := by
  unfold budget
  ring

/-- Combine the collision, mixed-degree, short-gap and scale-loss estimates. -/
theorem combine {F q K n V U W D X L M S : ℕ}
    (hcollision : F ≤ 2*q*(M + K*V + (n+K)*L) + q*V*n)
    (hdegree : M ≤ 2*K*S) (hshort : L ≤ K*U^2) (hscale : S ≤ W*D + X) :
    F ≤ budget q K n V U W D X := by
  apply hcollision.trans
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.add_le_add_right
        (hdegree.trans (Nat.mul_le_mul_left _ hscale)) _)
        (Nat.mul_le_mul_left _ hshort))) _

/-- Cancel the common error budget without natural-subtraction losses. -/
theorem budget_reflects_le {q K n V U W D T X : ℕ} (hq : 0 < q) (hK : 0 < K)
    (h : budget q K n V U W D T ≤ budget q K n V U W D X) : T ≤ X := by
  unfold budget at h
  have h₁ := Nat.le_of_add_le_add_right h
  have h₂ := Nat.le_of_mul_le_mul_left h₁ (Nat.mul_pos (by decide) hq)
  have h₃ := Nat.le_of_add_le_add_right (Nat.le_of_add_le_add_right h₂)
  have h₄ := Nat.le_of_mul_le_mul_left h₃ (Nat.mul_pos (by decide) hK)
  exact Nat.le_of_add_le_add_left h₄

/-- A positive retained mass witnesses actual increasing low and remote
pairs with all endpoint, separation and distance conditions intact. -/
theorem exists_separated_edge {J P : Finset ℕ} {R : ℕ → Finset ℕ}
    {w : ℕ → ℕ} {K A : ℕ} (h : 0 < mass J P R w K A) :
    ∃ a ∈ P, ∃ c ∈ P, a < c ∧ A*a < c ∧ 0 < w a * w c ∧
      ∃ j ∈ J, ∃ z ∈ R j, ∃ t ∈ R j, z < t ∧
        0 < Nat.dist (c-a) (t-z) ∧ Nat.dist (c-a) (t-z) ≤ K := by
  unfold mass at h
  obtain ⟨⟨a,c⟩, hac, hweight⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h)
  rcases Finset.mem_filter.mp hac with ⟨hactive, hsep⟩
  rcases Finset.mem_filter.mp hactive with ⟨hlow, ⟨d,hd⟩⟩
  rcases Finset.mem_filter.mp hlow with ⟨hlowprod, hlt⟩
  rcases Finset.mem_product.mp hlowprod with ⟨ha,hc⟩
  rcases Finset.mem_filter.mp hd with ⟨hgap, hpos, hdist⟩
  rcases Finset.mem_image.mp hgap with ⟨⟨j,⟨z,t⟩⟩, hr, rfl⟩
  rcases Finset.mem_sigma.mp hr with ⟨hj, hremote⟩
  rcases Finset.mem_filter.mp hremote with ⟨hremoteprod, hzt⟩
  rcases Finset.mem_product.mp hremoteprod with ⟨hz,ht⟩
  exact ⟨a,ha,c,hc,hlt,hsep,Nat.pos_of_ne_zero hweight,j,hj,z,hz,t,ht,hzt,hpos,hdist⟩


/-- The finite counting inequality before any analytic lower bound or
choice of a target weight. The only scale information is the explicit
forward-neighborhood bound, valid at each actual low mark. -/
theorem separated_budget {b : ℕ → ℕ} (code : EndpointGapInvolution.Consistent b)
    (J P : Finset ℕ) (R : ℕ → Finset ℕ) (w B : ℕ → ℕ) (H K A U D : ℕ)
    (hH : 0 < H)
    (hP : ∀ a ∈ P, EndpointGapInvolution.Mark b a)
    (hPbound : ∀ a ∈ P, 1 ≤ a ∧ a ≤ H)
    (hR : ∀ j ∈ J, ∀ r ∈ R j, EndpointGapInvolution.Mark b r)
    (hRbound : ∀ j ∈ J, ∀ r ∈ R j, B j < r ∧ r ≤ B j + H)
    (hfar : ∀ j ∈ J, H ≤ B j)
    (hdisjoint : ∀ j ∈ J, ∀ k ∈ J, ∀ x ∈ R j, x ∈ R k → j = k)
    (hw : ∀ a ∈ P, w a ≤ U)
    (hD : ∀ a ∈ P, (∑ c ∈ P with a < c ∧ c ≤ A*a, w c) ≤ D) :
    (∑ a ∈ P, w a)^2 * (∑ j ∈ J, (R j).card^2) ≤
      budget (WeightedSumsetLowerC022.binCount (2*H-1) K) K
        (∑ j ∈ J, (R j).card) (∑ a ∈ P, w a^2) U (∑ a ∈ P, w a) D
        (mass J P R w K A) := by
  have hS : participating J P R K ⊆ incPairs P :=
    Finset.filter_subset _ _
  exact combine
    (weighted_collision_38_add code J P R w B H K hH hP hPbound hR hRbound hfar hdisjoint)
    (weighted_collision_39 J P R w K)
    (ShortGapBudgetC022.short_gap_budget code P w K U hP hw)
    (CloseScaleBudgetC022.close_scale_budget P w A D (participating J P R K) hS hD)

/-- A scalar inequality on the original low and remote statistics forces
at least T weight on separated participating pairs. No mixed-edge
quantity or participation assumption appears in the scalar premise. -/
theorem force_separated_mass {b : ℕ → ℕ} (code : EndpointGapInvolution.Consistent b)
    (J P : Finset ℕ) (R : ℕ → Finset ℕ) (w B : ℕ → ℕ) (H K A U D T : ℕ)
    (hH : 0 < H) (hK : 0 < K)
    (hP : ∀ a ∈ P, EndpointGapInvolution.Mark b a)
    (hPbound : ∀ a ∈ P, 1 ≤ a ∧ a ≤ H)
    (hR : ∀ j ∈ J, ∀ r ∈ R j, EndpointGapInvolution.Mark b r)
    (hRbound : ∀ j ∈ J, ∀ r ∈ R j, B j < r ∧ r ≤ B j + H)
    (hfar : ∀ j ∈ J, H ≤ B j)
    (hdisjoint : ∀ j ∈ J, ∀ k ∈ J, ∀ x ∈ R j, x ∈ R k → j = k)
    (hw : ∀ a ∈ P, w a ≤ U)
    (hD : ∀ a ∈ P, (∑ c ∈ P with a < c ∧ c ≤ A*a, w c) ≤ D)
    (hslack : budget (WeightedSumsetLowerC022.binCount (2*H-1) K) K
        (∑ j ∈ J, (R j).card) (∑ a ∈ P, w a^2) U (∑ a ∈ P, w a) D T ≤
      (∑ a ∈ P, w a)^2 * (∑ j ∈ J, (R j).card^2)) :
    T ≤ mass J P R w K A := by
  have hq : 0 < WeightedSumsetLowerC022.binCount (2*H-1) K := by
    apply Nat.div_pos <;> omega
  exact budget_reflects_le hq hK (hslack.trans
    (separated_budget code J P R w B H K A U D hH hP hPbound hR hRbound
       hfar hdisjoint hw hD))

end SeparatedMixingC022

#print axioms SeparatedMixingC022.budget_eq
#print axioms SeparatedMixingC022.combine
#print axioms SeparatedMixingC022.budget_reflects_le
#print axioms SeparatedMixingC022.exists_separated_edge
#print axioms SeparatedMixingC022.separated_budget
#print axioms SeparatedMixingC022.force_separated_mass
