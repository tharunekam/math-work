import ActualAllDimensionalRectangleGeometry

namespace OMA.OriginalRectangleMass
open Finset Classical
open scoped BigOperators

private theorem popular_level {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) {α : ℝ} (pos : 0 ≤ α) (cap : ∀ x, f x ≤ 1) (mass : α ≤ 𝔼 x, f x) :
    α/2*(Fintype.card X : ℝ) ≤ ((univ.filter (fun x => α/2 ≤ f x)).card : ℝ) := by
  let A := univ.filter (fun x => α/2 ≤ f x)
  have point (x : X) : f x ≤ α/2+(if x ∈ A then (1:ℝ) else 0) := by
    by_cases hit : α/2 ≤ f x
    · have h := cap x
      simp only [A,mem_filter,mem_univ,true_and,if_pos hit]
      linarith
    · simp only [A,mem_filter,mem_univ,true_and,if_neg hit,add_zero]
      exact (lt_of_not_ge hit).le
  have step := Finset.expect_le_expect (s := univ) (fun x _ => point x)
  rw [Finset.expect_add_distrib,Fintype.expect_const] at step
  have good : α/2 ≤ 𝔼 x, if x ∈ A then (1:ℝ) else 0 := by linarith
  rw [Fintype.expect_eq_sum_div_card] at good
  apply (le_div_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ)<Fintype.card X)).mp
  simpa [Finset.sum_boole,A] using good

/-- A dense original marked array has many genuine direction tuples
with many actual heights, and each selected height has many original
origins supporting every required vertex. All cardinalities are measured
on the full input groups, with no model frequencies introduced. -/
theorem popular_actual_rectangles {G H : Type*} [AddCommGroup G] [Fintype G]
    [Fintype H] [Nonempty H] (m : ℕ) (A : Finset ((Fin m → G) × H))
    {d : ℝ} (pos : 0 ≤ d)
    (density : d ≤ 𝔼 z : H, 𝔼 w : Fin m → G, if (w,z) ∈ A then (1:ℝ) else 0) :
    let μ := d^(2^m)
    ∃ (T : Finset (Fin m → G)) (rows : (Fin m → G) → Finset H),
      μ/2*(Fintype.card (Fin m → G) : ℝ) ≤ T.card ∧
      ∀ h ∈ T, μ/4*(Fintype.card H : ℝ) ≤ (rows h).card ∧
        ∀ z ∈ rows h, μ/4*(Fintype.card (Fin m → G) : ℝ) ≤
          ((univ.filter (fun l : Fin m → G => ∀ v : Fin m → Bool,
            (actualCorner v l (l+h),z) ∈ A)).card : ℝ) := by
  intro μ
  let event (h : Fin m → G) (z : H) (l : Fin m → G) : ℝ :=
    if ∀ v : Fin m → Bool, (actualCorner v l (l+h),z) ∈ A then 1 else 0
  let row (h : Fin m → G) (z : H) := 𝔼 l : Fin m → G, event h z l
  let dir (h : Fin m → G) := 𝔼 z : H, row h z
  have eventCap (h z l) : event h z l ≤ 1 := by dsimp only [event]; split_ifs <;> norm_num
  have rowCap (h z) : row h z ≤ 1 := by
    simpa only [row,Fintype.expect_const] using
      Finset.expect_le_expect (s := univ) (fun l _ => eventCap h z l)
  have dirCap (h) : dir h ≤ 1 := by
    simpa only [dir,Fintype.expect_const] using
      Finset.expect_le_expect (s := univ) (fun z _ => rowCap h z)
  have initial := (pow_le_pow_left₀ pos density (2^m)).trans (empirical_original_direction_count m A)
  have reordered : μ ≤ 𝔼 h, dir h := by
    calc
      μ ≤ 𝔼 z : H, 𝔼 l : Fin m → G, 𝔼 h : Fin m → G, event h z l := initial
      _ = 𝔼 z : H, 𝔼 h : Fin m → G, row h z :=
        Finset.expect_congr rfl (fun z _ => Finset.expect_comm _ _ _)
      _ = _ := Finset.expect_comm _ _ _
  let T := univ.filter (fun h => μ/2 ≤ dir h)
  let rows (h : Fin m → G) := univ.filter (fun z => μ/4 ≤ row h z)
  have muPos : 0 ≤ μ := pow_nonneg pos _
  refine ⟨T,rows,popular_level dir muPos dirCap reordered,?_⟩
  intro h hh
  have threshold : μ/2 ≤ 𝔼 z, row h z := (mem_filter.mp hh).2
  have massRow := popular_level (row h) (div_nonneg muPos (by norm_num : (0:ℝ) ≤ 2)) (rowCap h) threshold
  refine ⟨by simpa only [rows,show μ/2/2=μ/4 by ring] using massRow,?_⟩
  intro z hz
  have massOrigin : μ/4 ≤ 𝔼 l, event h z l := (mem_filter.mp hz).2
  rw [Fintype.expect_eq_sum_div_card] at massOrigin
  apply (le_div_iff₀ (by exact_mod_cast Fintype.card_pos :
    (0:ℝ)<Fintype.card (Fin m → G))).mp
  simpa [event,Finset.sum_boole] using massOrigin

noncomputable def validOriginalOrigins {G H : Type*} [AddCommGroup G] [Fintype G]
    {m : ℕ} (A : Finset ((Fin m → G) × H)) (h : Fin m → G) (z : H) : Finset (Fin m → G) := by
  classical
  exact univ.filter fun x => ∀ v : Fin m → Bool, (actualCorner v x (x+h),z) ∈ A

private theorem cancel_original_card_means (s h n : ℝ) (hn : h≠0) (nn : n≠0) :
    s/n/h*(h*n)=s := by
  rw [←mul_assoc,div_mul_cancel₀ _ hn,div_mul_cancel₀ _ nn]

set_option maxHeartbeats 1600000 in
/-- Retain the *total* original origin mass across all heights on every selected
direction. This allows low-weight atoms to be discarded before selecting heights. -/
theorem popular_original_direction_total {G H : Type*} [AddCommGroup G] [Fintype G]
    [Fintype H] [Nonempty H] (m : ℕ) (A : Finset ((Fin m → G) × H))
    {d : ℝ} (hd : 0 ≤ d)
    (density : d ≤ 𝔼 z : H, 𝔼 w : Fin m → G, if (w,z) ∈ A then (1:ℝ) else 0) :
    ∃ T : Finset (Fin m → G), d^(2^m)/2*(Fintype.card (Fin m → G):ℝ) ≤ T.card ∧
      ∀ h ∈ T, d^(2^m)/2*(Fintype.card H:ℝ)*(Fintype.card (Fin m → G):ℝ) ≤
        ∑ z : H, ((validOriginalOrigins A h z).card:ℝ) := by
  classical
  let row (h : Fin m → G) (z : H) := 𝔼 x : Fin m → G,
    if ∀ v : Fin m → Bool, (actualCorner v x (x+h),z) ∈ A then (1:ℝ) else 0
  let dir (h : Fin m → G) := 𝔼 z : H, row h z
  have each (h z) : row h z ≤ 1 := by
    have bounded (x : Fin m → G) : (if ∀ v : Fin m → Bool, (actualCorner v x (x+h),z) ∈ A
        then (1:ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    simpa only [row,Fintype.expect_const] using Finset.expect_le_expect (s := univ) (fun x _ => bounded x)
  have cap (h) : dir h ≤ 1 := by
    simpa only [dir,Fintype.expect_const] using
      Finset.expect_le_expect (s := univ) (fun z _ => each h z)
  have raw := (pow_le_pow_left₀ hd density (2^m)).trans (empirical_original_direction_count m A)
  have mass : d^(2^m) ≤ 𝔼 h, dir h := by
    apply raw.trans_eq
    calc
      _ = 𝔼 z : H, 𝔼 h : Fin m → G, row h z :=
        Finset.expect_congr rfl (fun z _ => Finset.expect_comm _ _ _)
      _ = _ := Finset.expect_comm _ _ _
  let T := univ.filter fun h => d^(2^m)/2 ≤ dir h
  refine ⟨T,popular_level dir (pow_nonneg hd _) cap mass,?_⟩
  intro h hh
  have one (z : H) : row h z = ((validOriginalOrigins A h z).card:ℝ)/(Fintype.card (Fin m → G):ℝ) := by
    simp [row,Fintype.expect_eq_sum_div_card,Finset.sum_boole,validOriginalOrigins]
  have nz : (Fintype.card H:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have nx : (Fintype.card (Fin m → G):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have exactCount : dir h*((Fintype.card H:ℝ)*(Fintype.card (Fin m → G):ℝ)) =
      ∑ z : H, ((validOriginalOrigins A h z).card:ℝ) := by
    have sumRows := Finset.sum_congr (s₁ := univ) rfl (fun z _ => one z)
    change (𝔼 z, row h z)*_= _
    rw [Fintype.expect_eq_sum_div_card,sumRows,← Finset.sum_div]
    exact cancel_original_card_means _ _ _ nz nx
  calc
    _ = d^(2^m)/2*((Fintype.card H:ℝ)*(Fintype.card (Fin m → G):ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mem_filter.mp hh).2 (by positivity)
    _ = _ := exactCount

end OMA.OriginalRectangleMass
