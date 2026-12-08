import GenuineAllDimensionalRectangleMass

namespace OMA.OriginalRectangleMass
open Finset Classical
open scoped BigOperators

def actualCorner {G : Type*} {m : ℕ} (v : Fin m → Bool) (a b : Fin m → G) (i : Fin m) : G :=
  if v i then a i else b i

private theorem corner_cons {G : Type*} {m : ℕ} (v : Fin m → Bool) (c : Bool)
    (a b : G) (l r : Fin m → G) :
    actualCorner (Fin.cons c v) (Fin.cons a l) (Fin.cons b r) =
      Fin.cons (if c then a else b) (actualCorner v l r) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [actualCorner]

private theorem corner_product_cons {G : Type*} {m : ℕ} (f : (Fin (m+1) → G) → ℝ)
    (a b : G) (l r : Fin m → G) :
    (∏ v : Fin (m+1) → Bool, f (actualCorner v (Fin.cons a l) (Fin.cons b r))) =
      ∏ w : Fin m → Bool, f (Fin.cons a (actualCorner w l r))*f (Fin.cons b (actualCorner w l r)) := by
  classical
  let F (v : Fin (m+1) → Bool) := f (actualCorner v (Fin.cons a l) (Fin.cons b r))
  change (∏ v, F v)=_
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).prod_comp F]
  rw [Fintype.prod_prod_type,Fintype.prod_bool,Finset.prod_mul_distrib]
  change (∏ w, F (Fin.cons true w))*(∏ w, F (Fin.cons false w))=_
  simp only [F,corner_cons,if_true,Bool.false_eq_true,if_false]

set_option maxHeartbeats 1600000 in
/-- The recursive moment is exactly the average product over all actual
2^m corners of two independently sampled original endpoints. -/
theorem rectangle_mass_is_actual_corners {G : Type*} [Fintype G] [Nonempty G]
    (m : ℕ) (f : (Fin m → G) → ℝ) :
    (𝔼 l : Fin m → G, 𝔼 r : Fin m → G, ∏ v : Fin m → Bool, f (actualCorner v l r)) =
      rectangleMass m f := by
  induction m with
  | zero =>
    have same (v : Fin 0 → Bool) (l r : Fin 0 → G) :
        actualCorner v l r=(fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
    simp [rectangleMass,same]
  | succ m ih =>
    calc
      _ = 𝔼 a : G, 𝔼 l : Fin m → G, 𝔼 b : G, 𝔼 r : Fin m → G,
            ∏ v, f (actualCorner v (Fin.cons a l) (Fin.cons b r)) := by
        rw [split_original_axis]
        apply Finset.expect_congr rfl
        intro a _
        apply Finset.expect_congr rfl
        intro l _
        exact split_original_axis _
      _ = 𝔼 a : G, 𝔼 b : G, 𝔼 l : Fin m → G, 𝔼 r : Fin m → G,
            ∏ v, f (actualCorner v (Fin.cons a l) (Fin.cons b r)) := by
        apply Finset.expect_congr rfl
        intro a _
        exact Finset.expect_comm _ _ _
      _ = 𝔼 a : G, 𝔼 b : G, rectangleMass m (fun w => f (Fin.cons a w)*f (Fin.cons b w)) := by
        apply Finset.expect_congr rfl
        intro a _
        apply Finset.expect_congr rfl
        intro b _
        rw [← ih]
        apply Finset.expect_congr rfl
        intro l _
        apply Finset.expect_congr rfl
        intro r _
        exact corner_product_cons f a b l r
      _ = _ := by
        symm
        simpa only [rectangleMass,univ_product_univ] using
          expect_product' (univ : Finset G) (univ : Finset G)
            (fun a b => rectangleMass m (fun w => f (Fin.cons a w)*f (Fin.cons b w)))

/-- The genuine all-corner event and the original marked density are
computed on the very same input, including sparse and non-product
marked domains. The lower bound uses the exact power 2^m. -/
theorem empirical_full_rectangle_count {G H : Type*} [Fintype G] [Nonempty G] [Fintype H] [Nonempty H]
    (m : ℕ) (A : Finset ((Fin m → G) × H)) :
    (𝔼 z : H, 𝔼 w : Fin m → G, if (w,z) ∈ A then (1:ℝ) else 0)^(2^m) ≤
      𝔼 z : H, 𝔼 l : Fin m → G, 𝔼 r : Fin m → G,
        if ∀ v : Fin m → Bool, (actualCorner v l r,z) ∈ A then (1:ℝ) else 0 := by
  classical
  let f (z : H) (w : Fin m → G) : ℝ := if (w,z) ∈ A then 1 else 0
  have nonneg (z : H) (w : Fin m → G) : 0 ≤ f z w := by dsimp only [f]; split_ifs <;> norm_num
  have exactly (z : H) (l r : Fin m → G) :
      (∏ v : Fin m → Bool, f z (actualCorner v l r)) =
        if ∀ v : Fin m → Bool, (actualCorner v l r,z) ∈ A then (1:ℝ) else 0 := by
    by_cases all : ∀ v : Fin m → Bool, (actualCorner v l r,z) ∈ A
    · simp [f,all]
    · rw [if_neg all]
      push Not at all
      obtain ⟨v,hv⟩ := all
      exact Finset.prod_eq_zero (mem_univ v) (by simp [f,hv])
  have one (z : H) := genuine_rectangle_lower_bound m (f z) (nonneg z)
  have total := (mean_dyadic_power (fun z => 𝔼 w, f z w)
    (fun z => Finset.expect_nonneg (fun w _ => nonneg z w)) m).trans
      (Finset.expect_le_expect (s := univ) (fun z _ => one z))
  simp_rw [← rectangle_mass_is_actual_corners, exactly] at total
  exact total

/-- Sample the original basepoint and additive direction tuple directly.
The required mass is carried by genuine rectangles on those same actual
sidelengths, prior to any frequency or mode selection. -/
theorem empirical_original_direction_count {G H : Type*} [AddCommGroup G] [Fintype G]
    [Fintype H] [Nonempty H] (m : ℕ) (A : Finset ((Fin m → G) × H)) :
    (𝔼 z : H, 𝔼 w : Fin m → G, if (w,z) ∈ A then (1:ℝ) else 0)^(2^m) ≤
      𝔼 z : H, 𝔼 l : Fin m → G, 𝔼 h : Fin m → G,
        if ∀ v : Fin m → Bool, (actualCorner v l (l+h),z) ∈ A then (1:ℝ) else 0 := by
  classical
  apply (empirical_full_rectangle_count m A).trans_eq
  apply Finset.expect_congr rfl
  intro z _
  apply Finset.expect_congr rfl
  intro l _
  exact (Fintype.expect_equiv (Equiv.addLeft l) _ _ (fun _ => rfl)).symm

end OMA.OriginalRectangleMass
