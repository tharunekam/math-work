import Mathlib

namespace Erdos132.VerticalSpectrumLayers

open scoped BigOperators

/-- Each occupied level contributes one vertical gap for every population rank. -/
theorem rank_bound (Y G : Finset ℝ) (w cap : ℝ → ℕ) (k : ℕ)
    (between : ∀ a ∈ Y, ∀ b ∈ Y, a ≤ b →
      b-a ∈ G ∧ min (w a) (w b) ≤ cap (b-a)) :
    (Y.filter fun y => k < w y).card ≤ (G.filter fun v => k < cap v).card := by
  classical
  let T := Y.filter fun y => k < w y
  by_cases present : T.Nonempty
  · let b := T.min' present
    have hb : b ∈ T := Finset.min'_mem T present
    have base := Finset.mem_filter.mp hb
    change T.card ≤ _
    apply Finset.card_le_card_of_injOn (fun y : ℝ => y-b)
    · intro y hy
      have point := Finset.mem_filter.mp hy
      have atLeft : b ≤ y := Finset.min'_le T y hy
      have result := between b base.1 y point.1 atLeft
      exact Finset.mem_filter.mpr ⟨result.1,(lt_min_iff.mpr ⟨base.2,point.2⟩).trans_le result.2⟩
    · intro x hx y hy eq
      change x-b=y-b at eq
      linarith
  · have empty : T=∅ := Finset.not_nonempty_iff_eq_empty.mp present
    change T.card ≤ _
    simp [empty]

theorem truncated_sum {α : Type*} (S : Finset α) (f : α → ℕ) (T : ℕ) :
    (∑ k ∈ Finset.range T, (S.filter fun x => k < f x).card) =
      ∑ x ∈ S, min T (f x) := by
  classical
  calc
    _ = ∑ k ∈ Finset.range T, ∑ x ∈ S, if k < f x then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ x ∈ S, ∑ k ∈ Finset.range T, if k < f x then 1 else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      have sectionEq : (Finset.range T).filter (fun k => k < f x) =
          Finset.range (min T (f x)) := by
        ext k
        simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff]
      rw [← Finset.sum_filter,sectionEq]
      simp

theorem total (Y G : Finset ℝ) (w cap : ℝ → ℕ)
    (between : ∀ a ∈ Y, ∀ b ∈ Y, a ≤ b →
      b-a ∈ G ∧ min (w a) (w b) ≤ cap (b-a)) :
    (∑ y ∈ Y, w y) ≤ ∑ v ∈ G, cap v := by
  classical
  let T := ∑ y ∈ Y, w y
  have bounded (y : ℝ) (hy : y ∈ Y) : w y ≤ T :=
    Finset.single_le_sum (fun x _ => Nat.zero_le (w x)) hy
  calc
    _ = ∑ y ∈ Y, min T (w y) := by
      apply Finset.sum_congr rfl
      intro y hy
      exact (min_eq_right (bounded y hy)).symm
    _ = ∑ k ∈ Finset.range T, (Y.filter fun y => k < w y).card :=
      (truncated_sum Y w T).symm
    _ ≤ ∑ k ∈ Finset.range T, (G.filter fun v => k < cap v).card :=
      Finset.sum_le_sum fun k _ => rank_bound Y G w cap k between
    _ = ∑ v ∈ G, min T (cap v) := truncated_sum G cap T
    _ ≤ _ := Finset.sum_le_sum fun v _ => min_le_right _ _

noncomputable def squared (X Y : Finset ℝ) (v : ℝ) : Finset ℝ :=
  (X ×ˢ Y).image fun p => (p.1-p.2)^2+v^2

private theorem right_unique {a x y v : ℝ} (hx : a ≤ x) (hy : a ≤ y)
    (eq : (a-x)^2+v^2=(a-y)^2+v^2) : x=y := by
  rcases lt_trichotomy x y with less | same | more
  · have h := mul_pos (sub_pos.mpr less) (show 0 < x+y-2*a by linarith)
    nlinarith only [h,eq]
  · exact same
  · have h := mul_pos (sub_pos.mpr more) (show 0 < y+x-2*a by linarith)
    nlinarith only [h,eq]

/-- Pin the leftmost point of the two rows, so the squared distance determines
the horizontal coordinate uniquely on the opposite row. The coincident-row
case includes zero as required for the population mass inequality. -/
theorem squared_lower (X Y : Finset ℝ) (v : ℝ) :
    min X.card Y.card ≤ (squared X Y v).card := by
  classical
  by_cases xSome : X.Nonempty
  · by_cases ySome : Y.Nonempty
    · let a := X.min' xSome
      let b := Y.min' ySome
      have ha : a ∈ X := Finset.min'_mem X xSome
      have hb : b ∈ Y := Finset.min'_mem Y ySome
      by_cases ab : a ≤ b
      · apply (min_le_right X.card Y.card).trans
        apply Finset.card_le_card_of_injOn (fun y : ℝ => (a-y)^2+v^2)
        · intro y hy
          exact Finset.mem_image.mpr ⟨(a,y),Finset.mem_product.mpr ⟨ha,hy⟩,rfl⟩
        · intro y hy z hz eq
          exact right_unique (ab.trans (Finset.min'_le Y y hy))
            (ab.trans (Finset.min'_le Y z hz)) eq
      · have ba : b ≤ a := le_of_not_ge ab
        apply (min_le_left X.card Y.card).trans
        apply Finset.card_le_card_of_injOn (fun x : ℝ => (x-b)^2+v^2)
        · intro x hx
          exact Finset.mem_image.mpr ⟨(x,b),Finset.mem_product.mpr ⟨hx,hb⟩,rfl⟩
        · intro x hx z hz eq
          apply right_unique (v:=v) (ba.trans (Finset.min'_le X x hx))
            (ba.trans (Finset.min'_le X z hz))
          change (x-b)^2+v^2=(z-b)^2+v^2 at eq
          nlinarith only [eq]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ySome]
      simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp xSome]
    simp

theorem physical_total (Y G : Finset ℝ) (row spectrum : ℝ → Finset ℝ)
    (gaps : ∀ a ∈ Y, ∀ b ∈ Y, a ≤ b → b-a ∈ G)
    (observed : ∀ a ∈ Y, ∀ b ∈ Y, a ≤ b →
      squared (row a) (row b) (b-a) ⊆ spectrum (b-a)) :
    (∑ a ∈ Y, (row a).card) ≤ ∑ v ∈ G, (spectrum v).card := by
  apply total
  intro a ha b hb ordered
  exact ⟨gaps a ha b hb ordered,(squared_lower (row a) (row b) (b-a)).trans
    (Finset.card_le_card (observed a ha b hb ordered))⟩

#print axioms rank_bound
#print axioms truncated_sum
#print axioms total
#print axioms squared_lower
#print axioms physical_total

end Erdos132.VerticalSpectrumLayers
