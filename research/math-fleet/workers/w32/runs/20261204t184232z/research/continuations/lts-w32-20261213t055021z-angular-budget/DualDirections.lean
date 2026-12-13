namespace Fleet661DualDirections

open scoped BigOperators

/-- Two distinct pins witnessing the same target pair have perpendicular secants. -/
theorem shared_bisector_perp (ax ay bx bY cx cy dx dy : ℝ)
    (h1 : (ax-cx)^2+(ay-cy)^2=(ax-dx)^2+(ay-dy)^2)
    (h2 : (bx-cx)^2+(bY-cy)^2=(bx-dx)^2+(bY-dy)^2) :
    (ax-bx)*(dx-cx)+(ay-bY)*(dy-cy)=0 := by
  nlinarith [h1,h2]

/-- Exact offset of an integral bisector with a nonzero common secant factor. -/
theorem bisector_scaled_dot (ax ay bx bY dx dy g : ℤ)
    (hg : g ≠ 0)
    (h : (ax-bx)^2+(ay-bY)^2=(ax-bx-g*dx)^2+(ay-bY-g*dy)^2) :
    2*(ax*dx+ay*dy)=2*(bx*dx+bY*dy)+g*(dx^2+dy^2) := by
  have he : g*(2*(ax*dx+ay*dy)-(2*(bx*dx+bY*dy)+g*(dx^2+dy^2)))=0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hg)

/-- Finite Cauchy, proved by adding one row and summing its square differences. -/
theorem finite_cauchy {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ)*(∑ i ∈ s, (f i)^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hc : 2*f a*(∑ i ∈ s, f i) ≤ (s.card : ℝ)*(f a)^2 + ∑ i ∈ s, (f i)^2 := by
      calc
        _ = ∑ i ∈ s, (2*f a)*f i := by rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ s, ((f a)^2+(f i)^2) := by
          exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (f a-f i)]
        _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    nlinarith [ih,hc]

/-- The actual pair-incidence second moment, for multiplicity weights. -/
theorem finite_pair_energy {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ)*
      ((∑ i ∈ s, f i)+2*(∑ i ∈ s, ((f i)^2-f i)/2)) := by
  have h : (∑ i ∈ s, f i)+2*(∑ i ∈ s, ((f i)^2-f i)/2) =
      ∑ i ∈ s, (f i)^2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  exact finite_cauchy s f

/-- Sum pinned Cauchy over all rows of a finite palette multiplicity table. -/
theorem finite_row_energy {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → κ → ℝ) (N : ℝ) (hrows : ∀ a ∈ s, ∑ j ∈ t, f a j = N) :
    (s.card : ℝ)*N^2 ≤ (t.card : ℝ)*(∑ a ∈ s, ∑ j ∈ t, (f a j)^2) := by
  have h : ∀ a ∈ s, N^2 ≤ (t.card : ℝ)*(∑ j ∈ t, (f a j)^2) := by
    intro a ha
    rw [← hrows a ha]
    exact finite_cauchy t (f a)
  calc
    _ = ∑ a ∈ s, N^2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ a ∈ s, (t.card : ℝ)*(∑ j ∈ t, (f a j)^2) := Finset.sum_le_sum h
    _ = _ := by rw [Finset.mul_sum]

theorem second_moment_discriminant (E Q S : ℝ)
    (h : E^2 ≤ Q*(E+2*S)) :
    (2*E-Q)^2 ≤ Q^2+8*Q*S := by
  nlinarith [h]

/-- Combine the two incidence moments without a division or a positive-size premise. -/
theorem dual_energy_combined (M N K E Q S : ℝ)
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hS : 0 ≤ S)
    (h1 : M*N^2 ≤ K*(M*N+2*E))
    (h2 : E^2 ≤ Q*(E+2*S)) :
    M*N^2 ≤ K*(M*N+Q+Real.sqrt (Q^2+8*Q*S)) := by
  have hd : 0 ≤ Q^2+8*Q*S := by positivity
  have hs := Real.sq_sqrt hd
  have hn := Real.sqrt_nonneg (Q^2+8*Q*S)
  have he : 2*E ≤ Q+Real.sqrt (Q^2+8*Q*S) := by
    by_contra! ht
    have hp : 0 < (2*E-Q-Real.sqrt (Q^2+8*Q*S))*
        (2*E-Q+Real.sqrt (Q^2+8*Q*S)) := mul_pos (by linarith) (by linarith)
    nlinarith [second_moment_discriminant E Q S h2]
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hK)

end Fleet661DualDirections
