import FirstDerivativeIntegral
import ExteriorFrequencies

namespace Fleet687.ClassicalPairs
open Set Finset MeasureTheory

/-- Sum a whole block of nonstationary integrals when the slope separation is
at least L times its integer distance from the boundary. -/
private theorem tilted_exterior_block (F g dg : ℝ → ℝ) {a b U L : ℝ} (ab : a ≤ b)
    (up : 0 < U) (lp : 0 < L) (s : Finset ℕ) (v : ℕ → ℝ) (d : ℕ → ℕ) {K : ℕ}
    (df : ∀ x ∈ uIcc a b, HasDerivAt F (g x) x)
    (dd : ∀ x ∈ uIcc a b, HasDerivAt g (dg x) x) (cont : ContinuousOn dg (uIcc a b))
    (sgn : (∀ x ∈ uIcc a b, 0 ≤ dg x) ∨ (∀ x ∈ uIcc a b, dg x ≤ 0))
    (inside : ∀ j ∈ s, d j ∈ Finset.Ico 1 K) (inj : ∀ j ∈ s, ∀ k ∈ s, d j=d k → j=k)
    (sep : ∀ j ∈ s, ∀ x ∈ uIcc a b, L*d j ≤ |g x-v j|) :
    ‖∑ j ∈ s, ∫ x in a..b, cisPhase (U*(F x-v j*x))‖ ≤ 4*(4/(U*L))*(K:ℝ)^((1:ℝ)/4) := by
  apply exterior_frequencies s _ d (by positivity) inside inj
  intro j hj
  have dp : 0 < (d j:ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (inside j hj)).1
  have line (x : ℝ) : HasDerivAt (fun y : ℝ ↦ v j*y) (v j) x := by
    simpa using (hasDerivAt_id x).const_mul (v j)
  have bound := first_derivative_integral (fun y ↦ F y-v j*y) (fun y ↦ g y-v j) dg ab up
    (mul_pos lp dp) (fun x hx ↦ (df x hx).sub (line x))
    (fun x hx ↦ (dd x hx).sub_const (v j)) cont (sep j hj) sgn
  exact bound.trans_eq (by field_simp [up.ne',lp.ne',dp.ne'] <;> ring)

theorem left_exterior_block (F g dg : ℝ → ℝ) {a b U L : ℝ} (ab : a ≤ b)
    (up : 0 < U) (lp : 0 < L) (s : Finset ℕ) (B : ℕ)
    (df : ∀ x ∈ uIcc a b, HasDerivAt F (g x) x)
    (dd : ∀ x ∈ uIcc a b, HasDerivAt g (dg x) x) (cont : ContinuousOn dg (uIcc a b))
    (sgn : (∀ x ∈ uIcc a b, 0 ≤ dg x) ∨ (∀ x ∈ uIcc a b, dg x ≤ 0))
    (below : ∀ j ∈ s, j < B) (edge : ∀ x ∈ uIcc a b, L*B ≤ g x) :
    ‖∑ j ∈ s, ∫ x in a..b, cisPhase (U*(F x-(L*j)*x))‖ ≤
      4*(4/(U*L))*((B+1:ℕ):ℝ)^((1:ℝ)/4) := by
  apply tilted_exterior_block F g dg ab up lp s (fun j ↦ L*j) (fun j ↦ B-j) df dd cont sgn
  · intro j hj
    exact Finset.mem_Ico.mpr ⟨by have := below j hj; omega,by omega⟩
  · intro j hj k hk eq
    have := below j hj
    have := below k hk
    omega
  · intro j hj x hx
    rw [Nat.cast_sub (below j hj).le,mul_sub]
    exact le_trans (by linarith [edge x hx]) (le_abs_self _)

theorem right_exterior_block (F g dg : ℝ → ℝ) {a b U L : ℝ} (ab : a ≤ b)
    (up : 0 < U) (lp : 0 < L) (s : Finset ℕ) (B K : ℕ)
    (df : ∀ x ∈ uIcc a b, HasDerivAt F (g x) x)
    (dd : ∀ x ∈ uIcc a b, HasDerivAt g (dg x) x) (cont : ContinuousOn dg (uIcc a b))
    (sgn : (∀ x ∈ uIcc a b, 0 ≤ dg x) ∨ (∀ x ∈ uIcc a b, dg x ≤ 0))
    (above : ∀ j ∈ s, B < j ∧ j < K) (edge : ∀ x ∈ uIcc a b, g x ≤ L*B) :
    ‖∑ j ∈ s, ∫ x in a..b, cisPhase (U*(F x-(L*j)*x))‖ ≤ 4*(4/(U*L))*(K:ℝ)^((1:ℝ)/4) := by
  apply tilted_exterior_block F g dg ab up lp s (fun j ↦ L*j) (fun j ↦ j-B) df dd cont sgn
  · intro j hj
    obtain ⟨lo,hi⟩ := above j hj
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  · intro j hj k hk eq
    obtain ⟨jlo,_⟩ := above j hj
    obtain ⟨klo,_⟩ := above k hk
    omega
  · intro j hj x hx
    rw [Nat.cast_sub (above j hj).1.le,mul_sub]
    exact le_trans (by linarith [edge x hx]) (neg_le_abs _)

theorem negative_exterior_block (F g dg : ℝ → ℝ) {a b U L : ℝ} (ab : a ≤ b)
    (up : 0 < U) (lp : 0 < L) (s : Finset ℕ) (K : ℕ)
    (df : ∀ x ∈ uIcc a b, HasDerivAt F (g x) x)
    (dd : ∀ x ∈ uIcc a b, HasDerivAt g (dg x) x) (cont : ContinuousOn dg (uIcc a b))
    (sgn : (∀ x ∈ uIcc a b, 0 ≤ dg x) ∨ (∀ x ∈ uIcc a b, dg x ≤ 0))
    (idx : s ⊆ Finset.Ico 1 K) (edge : ∀ x ∈ uIcc a b, 0 ≤ g x) :
    ‖∑ j ∈ s, ∫ x in a..b, cisPhase (U*(F x-(-(L*j))*x))‖ ≤ 4*(4/(U*L))*(K:ℝ)^((1:ℝ)/4) := by
  apply tilted_exterior_block F g dg ab up lp s (fun j ↦ -(L*j)) id df dd cont sgn
    (fun _ hj ↦ idx hj) (fun _ _ _ _ eq ↦ eq)
  intro j _ x hx
  exact le_trans (by dsimp; linarith [edge x hx]) (le_abs_self _)

#print axioms left_exterior_block
#print axioms right_exterior_block
#print axioms negative_exterior_block
end Fleet687.ClassicalPairs
