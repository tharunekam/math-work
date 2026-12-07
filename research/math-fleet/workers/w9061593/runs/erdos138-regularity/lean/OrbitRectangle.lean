import OrbitGlobalization

namespace E138Regularity.Higher

open Finset OMA.AP4Counting
open scoped BigOperators ComplexConjugate

/-- A common pair of bounded functions forces a positive four-corner
average for the actual tests. The tests' local periods may differ. -/
theorem common_weights_force_rectangle {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (u : X → ℂ) (v : Y → ℂ) (A : X → Y → ℂ)
    (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) :
    ‖𝔼 x : X, u x * (𝔼 y : Y, v y * A x y)‖^4 ≤
      𝔼 p : Y × Y, 𝔼 x : X, 𝔼 x' : X,
        (A x p.1 * conj (A x p.2) * conj (A x' p.1) * A x' p.2).re := by
  let W (p : Y × Y) := conj (v p.1) * v p.2
  let Q (p : Y × Y) := 𝔼 x : X, conj (A x p.1) * A x p.2
  let B (x : X) := 𝔼 y : Y, v y * A x y
  have hW (p : Y × Y) : ‖W p‖ ≤ 1 := by
    rw [W, norm_mul, Complex.norm_conj]
    simpa only [one_mul] using mul_le_mul (hv p.1) (hv p.2) (norm_nonneg _) zero_le_one
  have row (x : X) : ‖B x‖^2 =
      𝔼 p : Y × Y, (W p * (conj (A x p.1) * A x p.2)).re := by
    rw [← Complex.normSq_eq_norm_sq, B, complex_normSq_expect]
    simp only [← Finset.univ_product_univ, Finset.expect_product, W,
      map_mul, mul_comm, mul_left_comm, mul_assoc]
  have identity : (𝔼 x : X, ‖B x‖^2) = (𝔼 p : Y × Y, W p * Q p).re := by
    simp_rw [row]
    rw [Finset.expect_comm]
    simp only [Q, Finset.mul_expect, Complex.re_expect]
  have first : ‖𝔼 x : X, u x * B x‖^2 ≤ ‖𝔼 p : Y × Y, W p * Q p‖ :=
    (complex_strip_weight u B hu).trans (identity.trans_le (Complex.re_le_norm _))
  have bound : ‖𝔼 x : X, u x * B x‖^4 ≤ 𝔼 p : Y × Y, ‖Q p‖^2 := by
    calc
      _ = (‖𝔼 x : X, u x * B x‖^2)^2 := by ring
      _ ≤ ‖𝔼 p : Y × Y, W p * Q p‖^2 := pow_le_pow_left₀ (sq_nonneg _) first 2
      _ ≤ _ := complex_strip_weight W Q hW
  refine bound.trans_eq ?_
  apply Finset.expect_congr rfl
  intro p _
  rw [← Complex.normSq_eq_norm_sq, Q, complex_normSq_expect]
  simp only [map_mul, Complex.conj_conj, mul_assoc]

/-- The four corner differences automatically form the additive
parallelogram used to integrate the one-direction derivative tests. -/
theorem rectangle_shift_relation {G : Type*} [AddCommGroup G] (x x' y y' : G) :
    (y-x) + (y'-x') = (y'-x) + (y-x') := by abel

/-- Extend the derivative tests by zero off the selected shifts.
The shear (x,h) ↦ (x,x+h) turns them into tests indexed by graph edges. -/
theorem derivative_tests_force_rectangle {G : Type*} [Fintype G] [AddCommGroup G]
    [DecidableEq G] (H : Finset G) (g : G → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (K : G → G → ℂ) (η : ℝ) (hη : 0 ≤ η)
    (corr : ∀ h ∈ H, η ≤ (𝔼 x : G, g x * g (x+h) * K h x).re) :
    let A (x y : G) := if y-x ∈ H then K (y-x) x else 0
    ((H.card : ℝ) / Fintype.card G * η)^4 ≤
      𝔼 p : G × G, 𝔼 x : G, 𝔼 x' : G,
        (A x p.1 * conj (A x p.2) * conj (A x' p.1) * A x' p.2).re := by
  classical
  intro A
  let T := 𝔼 x : G, g x * (𝔼 y : G, g y * A x y)
  let B (x h : G) := if h ∈ H then g x * g (x+h) * K h x else 0
  have shift (x : G) : g x * (𝔼 y : G, g y * A x y) = 𝔼 h : G, B x h := by
    rw [Finset.mul_expect]
    symm
    apply Fintype.expect_equiv (Equiv.addLeft x)
    intro h
    change B x h = g x * (g (x+h) * A x (x+h))
    have sub : (x+h)-x=h := by abel
    by_cases hm : h ∈ H <;> simp [B,A,sub,hm,mul_assoc]
  have signal : (H.card : ℝ) / Fintype.card G * η ≤ T.re := by
    have expand : T = 𝔼 h : G, 𝔼 x : G, B x h := by
      dsimp only [T]
      simp_rw [shift]
      exact Finset.expect_comm _ _ _
    have lower (h : G) : (if h ∈ H then (1 : ℝ) else 0) * η ≤ (𝔼 x : G, B x h).re := by
      by_cases hm : h ∈ H
      · simpa only [hm, if_true, one_mul, B] using corr h hm
      · simp [hm,B]
    have avg := Finset.expect_le_expect (s := (univ : Finset G)) (fun h _ => lower h)
    have card : (𝔼 h : G, if h ∈ H then (1 : ℝ) else 0) = H.card / (Fintype.card G : ℝ) := by
      rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
      simp
    rw [← Finset.expect_mul, card, ← Complex.re_expect] at avg
    rwa [expand]
  have pos : 0 ≤ (H.card : ℝ) / Fintype.card G * η :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hη
  exact (pow_le_pow_left₀ pos (signal.trans (Complex.re_le_norm T)) 4).trans
    (common_weights_force_rectangle g g A hg hg)

end E138Regularity.Higher
