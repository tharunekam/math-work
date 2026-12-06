import W57TubeProjection

namespace W57.TubeProjection

/-- An interval of width W on each of two sides contains at most 4W+2
points if two points on the same side have projections at least 1/2 apart. -/
theorem card_le_of_projection {α : Type*} (S : Finset α) (u : α → ℝ) (side : α → Bool)
    {A W : ℝ} (hW : 0 ≤ W) (hl : ∀ x ∈ S, A ≤ u x) (hr : ∀ x ∈ S, u x ≤ A+W)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → side x = side y → 1 ≤ 2*|u x-u y|) :
    (S.card : ℝ) ≤ 4*W+2 := by
  classical
  let bin (x : α) := ⌊2*(u x-A)⌋₊
  let code (x : α) := (side x,bin x)
  let T := (Finset.univ : Finset Bool) ×ˢ Finset.range (⌊2*W⌋₊+1)
  have hpos (x) (hx : x ∈ S) : 0 ≤ 2*(u x-A) := by linarith [hl x hx]
  have hlow (x) (hx : x ∈ S) : (bin x : ℝ) ≤ 2*(u x-A) := Nat.floor_le (hpos x hx)
  have hhigh (x) : 2*(u x-A) < (bin x : ℝ)+1 := Nat.lt_floor_add_one _
  have hinj : Set.InjOn code (S : Set α) := by
    intro x hx y hy he
    have hside : side x = side y := congrArg Prod.fst he
    have hbin : bin x = bin y := congrArg Prod.snd he
    by_contra hne
    have hfar := hsep x hx y hy hne hside
    have ha := hlow x hx
    have hb := hhigh x
    rw [hbin] at ha hb
    have hc := hlow y hy
    have hd := hhigh y
    have hnear : |u x-u y| < 1/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hsub : S.image code ⊆ T := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _,Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    exact Nat.floor_le_floor (show 2*(u x-A) ≤ 2*W by linarith [hr x hx])
  have hn : S.card ≤ 2*(⌊2*W⌋₊+1) := by
    calc
      _ = (S.image code).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ T.card := Finset.card_le_card hsub
      _ = _ := by simp [T]
  have hn' : (S.card : ℝ) ≤ 2*((⌊2*W⌋₊ : ℝ)+1) := by exact_mod_cast hn
  have hw := Nat.floor_le (show 0 ≤ 2*W by positivity)
  linarith

/-- Uniform count of the starting sites of approximate realizations of t.
Each starting site may use its own endpoint anywhere on the circle. -/
theorem approximate_starts_card (S : Finset ℂ) (t : ℂ) {D L η : ℝ}
    (hL : 0 ≤ L) (hD : 4*(L+1) ≤ D) (hη : 0 ≤ η) (hη' : η ≤ 1/4)
    (hnorm : ∀ x ∈ S, ‖x‖ = D)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y)
    (hstep : ∀ x ∈ S, ∃ y : ℂ, ‖y‖ = D ∧ 1 ≤ ‖y-x‖ ∧ ‖y-x‖ ≤ L ∧ ‖(y-x)-t‖ ≤ η) :
    (S.card : ℝ) ≤ 12*D*η+2 := by
  classical
  let u (x : ℂ) := (turn t x).re
  let side (x : ℂ) := decide (0 ≤ (turn t x).im)
  let A := -‖t‖/2 - (3/2)*D*η
  let W := 3*D*η
  have hp : 0 < D := by linarith
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hs (x) (hx : x ∈ S) : t ≠ 0 ∧ |u x + ‖t‖/2| ≤ (3/2)*D*η ∧ |u x| ≤ D/2 := by
    obtain ⟨y, hy, hlo, hhi, he⟩ := hstep x hx
    exact strip_of_step hD hη hη' (hnorm x hx) hy hlo hhi he
  have hl (x) (hx : x ∈ S) : A ≤ u x := by
    have h := (abs_le.mp (hs x hx).2.1).1
    dsimp only [A]
    linarith
  have hr (x) (hx : x ∈ S) : u x ≤ A+W := by
    have h := (abs_le.mp (hs x hx).2.1).2
    dsimp only [A, W]
    linarith
  have hsides (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hne : x ≠ y) (he : side x = side y) :
      1 ≤ 2*|u x-u y| := by
    obtain ⟨ht,_,hxu⟩ := hs x hx
    have hyu := (hs y hy).2.2
    have hsign : (0 ≤ (turn t x).im ∧ 0 ≤ (turn t y).im) ∨
        ((turn t x).im ≤ 0 ∧ (turn t y).im ≤ 0) := by
      by_cases h₁ : 0 ≤ (turn t x).im
      · left
        refine ⟨h₁, ?_⟩
        by_contra h₂
        simp [side, h₁, h₂] at he
      · right
        refine ⟨(lt_of_not_ge h₁).le, ?_⟩
        by_contra! h₂
        simp [side, h₁, h₂.le] at he
    have hmetric := dist_le_two_projection hp ((norm_turn ht x).trans (hnorm x hx))
      ((norm_turn ht y).trans (hnorm y hy)) hxu hyu hsign
    rw [dist_turn ht] at hmetric
    exact (hsep x hx y hy hne).trans hmetric
  have hcnt := card_le_of_projection S u side hW hl hr hsides
  dsimp only [W] at hcnt
  linarith only [hcnt]

end W57.TubeProjection

#print axioms W57.TubeProjection.approximate_starts_card
