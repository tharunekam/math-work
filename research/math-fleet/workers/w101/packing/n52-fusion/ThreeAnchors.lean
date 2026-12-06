import OMAStatements.S_mo_314229

/-!
# A forbidden local arrangement of three distinct oblongs

The right end of row 46 forces the horizontal unit domino. The next row
would then require a second tile of width one. The argument only inspects
neighbours of three cells and applies to every positive oblong inventory.
-/

namespace OblongLocalGeometry
open OMA.S_mo_314229

structure Box where
  x : ℕ
  y : ℕ
  w : ℕ
  h : ℕ

def Box.covers (b : Box) (i j : ℕ) : Prop :=
  b.x ≤ i ∧ i < b.x + b.w ∧ b.y ≤ j ∧ j < b.y + b.h

private theorem forbidden_boxes (A : Finset ℕ) (box : ℕ → Box)
    (pos : ∀ k ∈ A, 0 < k)
    (shape : ∀ k, ((box k).w = k ∧ (box k).h = k+1) ∨
      ((box k).w = k+1 ∧ (box k).h = k))
    (cover : ∀ i < 198, ∀ j < 198, ∃! k, k ∈ A ∧ (box k).covers i j)
    (m45 : 45 ∈ A) (m47 : 47 ∈ A) (m49 : 49 ∈ A)
    (h45 : box 45 = ⟨105,0,45,46⟩) (h47 : box 47 = ⟨150,0,48,47⟩)
    (h49 : box 49 = ⟨149,47,49,50⟩) : False := by
  have avoid {k l i j : ℕ} (hk : k ∈ A) (hl : l ∈ A) (hne : k ≠ l)
      (hi : i < 198) (hj : j < 198) (occ : (box l).covers i j) :
      ¬ (box k).covers i j :=
    fun overlap => hne ((cover i hi j hj).unique ⟨hk, overlap⟩ ⟨hl, occ⟩)
  obtain ⟨a, ⟨ha, ac⟩, _⟩ := cover 149 (by decide) 46 (by decide)
  have a45 : a ≠ 45 := by
    rintro rfl
    rw [h45] at ac
    norm_num [Box.covers] at ac
  have a47 : a ≠ 47 := by
    rintro rfl
    rw [h47] at ac
    norm_num [Box.covers] at ac
  have a49 : a ≠ 49 := by
    rintro rfl
    rw [h49] at ac
    norm_num [Box.covers] at ac
  have above := avoid ha m45 a45 (i := 149) (j := 45) (by decide) (by decide)
    (by rw [h45]; norm_num [Box.covers])
  have below := avoid ha m49 a49 (i := 149) (j := 47) (by decide) (by decide)
    (by rw [h49]; norm_num [Box.covers])
  have right := avoid ha m47 a47 (i := 150) (j := 46) (by decide) (by decide)
    (by rw [h47]; norm_num [Box.covers])
  have ⟨a1, ax, ay, aw, ah⟩ : a = 1 ∧ (box a).x = 148 ∧ (box a).y = 46 ∧
      (box a).w = 2 ∧ (box a).h = 1 := by
    have positive := pos a ha
    unfold Box.covers at ac above below right
    rcases shape a with ⟨hw, hh⟩ | ⟨hw, hh⟩ <;> omega
  obtain ⟨b, ⟨hb, bc⟩, _⟩ := cover 147 (by decide) 46 (by decide)
  have ba : b ≠ a := by
    rintro rfl
    unfold Box.covers at bc
    omega
  have b45 : b ≠ 45 := by
    rintro rfl
    rw [h45] at bc
    norm_num [Box.covers] at bc
  have aboveB := avoid hb m45 b45 (i := 147) (j := 45) (by decide) (by decide)
    (by rw [h45]; norm_num [Box.covers])
  have rightB := avoid hb ha ba (i := 148) (j := 46) (by decide) (by decide)
    (by simp [Box.covers, ax, ay, aw, ah])
  have ⟨bend, bdown⟩ : (box b).x + (box b).w = 148 ∧ (box b).covers 147 47 := by
    have positive := pos b hb
    unfold Box.covers at bc aboveB rightB ⊢
    rcases shape b with ⟨hw, hh⟩ | ⟨hw, hh⟩ <;> omega
  obtain ⟨c, ⟨hc, cc⟩, _⟩ := cover 148 (by decide) 47 (by decide)
  have cb : c ≠ b := by
    rintro rfl
    unfold Box.covers at cc
    omega
  have c49 : c ≠ 49 := by
    rintro rfl
    rw [h49] at cc
    norm_num [Box.covers] at cc
  have leftC := avoid hc hb cb (i := 147) (j := 47) (by decide) (by decide) bdown
  have rightC := avoid hc m49 c49 (i := 149) (j := 47) (by decide) (by decide)
    (by rw [h49]; norm_num [Box.covers])
  have ca : c = a := by
    have positive := pos c hc
    unfold Box.covers at cc leftC rightC
    rcases shape c with ⟨hw, hh⟩ | ⟨hw, hh⟩ <;> omega
  rw [ca] at cc
  unfold Box.covers at cc
  omega

/-- No exact cover by distinct positive oblongs can preserve these three
placements. The other labels, their positions and their orientations are free. -/
theorem no_three_anchors (A : Finset ℕ) (x y : ℕ → ℕ) (r : ℕ → Bool)
    (pos : ∀ k ∈ A, 0 < k)
    (cover : ∀ i < 198, ∀ j < 198, ∃! k, k ∈ A ∧ x k ≤ i ∧ i < x k + wd k (r k) ∧
      y k ≤ j ∧ j < y k + ht k (r k))
    (m45 : 45 ∈ A) (m47 : 47 ∈ A) (m49 : 49 ∈ A) :
    ¬ (x 45 = 105 ∧ y 45 = 0 ∧ r 45 = true ∧
       x 47 = 150 ∧ y 47 = 0 ∧ r 47 = false ∧
       x 49 = 149 ∧ y 49 = 47 ∧ r 49 = true) := by
  rintro ⟨x45, y45, r45, x47, y47, r47, x49, y49, r49⟩
  let box (k : ℕ) : Box := ⟨x k, y k, wd k (r k), ht k (r k)⟩
  have shape (k : ℕ) : ((box k).w = k ∧ (box k).h = k+1) ∨
      ((box k).w = k+1 ∧ (box k).h = k) := by
    cases h : r k <;> simp [box, h, wd, ht]
  exact forbidden_boxes A box pos shape cover m45 m47 m49
    (by simp [box, x45, y45, r45, wd, ht])
    (by simp [box, x47, y47, r47, wd, ht])
    (by simp [box, x49, y49, r49, wd, ht])

#print axioms no_three_anchors
end OblongLocalGeometry
