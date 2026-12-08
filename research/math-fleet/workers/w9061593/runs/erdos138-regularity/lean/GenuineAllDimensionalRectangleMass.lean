import Mathlib

namespace OMA.OriginalRectangleMass
open Finset
open scoped BigOperators

private theorem mean_square {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (𝔼 x, f x)^2 ≤ 𝔼 x, (f x)^2 := by
  simpa only [one_mul,one_pow,Fintype.expect_const] using
    Finset.expect_mul_sq_le_sq_mul_sq univ (fun _ : X => (1:ℝ)) f

theorem mean_dyadic_power {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) (positive : ∀ x, 0 ≤ f x) (m : ℕ) :
    (𝔼 x, f x)^(2^m) ≤ 𝔼 x, (f x)^(2^m) := by
  have base : 0 ≤ 𝔼 x, f x := Finset.expect_nonneg (fun x _ => positive x)
  induction m with
  | zero => simp
  | succ m ih =>
    have step := (pow_le_pow_left₀ (pow_nonneg base (2^m)) ih 2).trans
      (mean_square (fun x => (f x)^(2^m)))
    simpa only [pow_succ (2:ℕ) m,pow_mul] using step

theorem split_original_axis {G : Type*} [Fintype G] {m : ℕ}
    (F : (Fin (m+1) → G) → ℝ) :
    (𝔼 h, F h) = 𝔼 a : G, 𝔼 t : Fin m → G, F (Fin.cons a t) := by
  classical
  calc
    _ = 𝔼 z : G × (Fin m → G), F (Fin.cons z.1 z.2) :=
      (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (m+1) => G) _ _ (fun _ => rfl)).symm
    _ = _ := by simpa only [univ_product_univ] using
      (expect_product' (univ : Finset G) (univ : Finset (Fin m → G)) (fun a t => F (Fin.cons a t)))

private theorem gather_pair {G X : Type*} [Fintype G] [Fintype X] (g : X → G → ℝ) :
    (𝔼 z : G × G, 𝔼 t : X, g t z.1*g t z.2) = 𝔼 t : X, (𝔼 a : G, g t a)^2 := by
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro t _
  rw [pow_two,Fintype.expect_mul_expect]
  simpa only [univ_product_univ] using
    (expect_product' (univ : Finset G) (univ : Finset G) (fun a b => g t a*g t b))

/-- Double every original coordinate independently. Products are always
evaluated on actual sites. In the zero-dimensional case there is exactly
one site. -/
noncomputable def rectangleMass {G : Type*} [Fintype G] :
    (m : ℕ) → ((Fin m → G) → ℝ) → ℝ
  | 0, f => f (fun i => Fin.elim0 i)
  | m+1, f => 𝔼 z : G × G, rectangleMass m (fun t => f (Fin.cons z.1 t)*f (Fin.cons z.2 t))

/-- At density d, genuine m-rectangles have unnormalized probability
at least d^(2^m) in every dimension, on an arbitrary original support. -/
theorem genuine_rectangle_lower_bound {G : Type*} [Fintype G] [Nonempty G]
    (m : ℕ) (f : (Fin m → G) → ℝ) (nonnegative : ∀ w, 0 ≤ f w) :
    (𝔼 w, f w)^(2^m) ≤ rectangleMass m f := by
  induction m with
  | zero =>
    have same : (𝔼 w, f w)=f (fun i : Fin 0 => Fin.elim0 i) := by
      calc
        _ = 𝔼 _w : Fin 0 → G, f (fun i : Fin 0 => Fin.elim0 i) :=
          Finset.expect_congr rfl (fun w _ => congrArg f (Subsingleton.elim _ _))
        _ = _ := Fintype.expect_const _
    simp only [rectangleMass,pow_zero,pow_one,same,le_refl]
  | succ m ih =>
    let row (t : Fin m → G) (a : G) := f (Fin.cons a t)
    let F (z : G × G) (t : Fin m → G) := row t z.1*row t z.2
    have nonneg (z : G × G) (t : Fin m → G) : 0 ≤ F z t :=
      mul_nonneg (nonnegative _) (nonnegative _)
    have first : (𝔼 w, f w)^2 ≤ 𝔼 z : G × G, 𝔼 t : Fin m → G, F z t := by
      change _ ≤ 𝔼 z : G × G, 𝔼 t : Fin m → G, row t z.1*row t z.2
      rw [gather_pair, split_original_axis, Finset.expect_comm]
      exact mean_square (fun t : Fin m → G => 𝔼 a : G, row t a)
    calc
      _ = ((𝔼 w, f w)^2)^(2^m) := by
        rw [← pow_mul,pow_succ, Nat.mul_comm 2 (2^m)]
      _ ≤ (𝔼 z : G × G, 𝔼 t : Fin m → G, F z t)^(2^m) :=
        pow_le_pow_left₀ (sq_nonneg _) first _
      _ ≤ 𝔼 z : G × G, (𝔼 t : Fin m → G, F z t)^(2^m) :=
        mean_dyadic_power _ (fun z => Finset.expect_nonneg (fun t _ => nonneg z t)) m
      _ ≤ 𝔼 z : G × G, rectangleMass m (F z) :=
        Finset.expect_le_expect (s := univ) (fun z _ => ih (F z) (nonneg z))
      _ = _ := rfl

end OMA.OriginalRectangleMass
