import Refinements

namespace W101.CrossSquares

open OMA.S_mo_314229

/-- Embed finite rectangle packings into separated panels on a common board. -/
private theorem tiles_of_panels {I : Type} [Inhabited I] (A : Finset ℕ) (s : ℕ)
    (labels : I → Finset ℕ) (X Y W H : I → ℕ)
    (panel : ∀ i, RectPacking (labels i) (W i) (H i))
    (covers : ∀ k ∈ A, ∃ i, k ∈ labels i)
    (fits : ∀ i, X i + W i ≤ s ∧ Y i + H i ≤ s)
    (separated : ∀ i j : I, i ≠ j →
      X i + W i ≤ X j ∨ X j + W j ≤ X i ∨
      Y i + H i ≤ Y j ∨ Y j + H j ≤ Y i)
    (area : ∑ k ∈ A, k * (k+1) = s*s) (positive : 0 < s) : Tiles A := by
  classical
  let owner (k : ℕ) : I := if hk : k ∈ A then (covers k hk).choose else default
  have owned (k : ℕ) (hk : k ∈ A) : k ∈ labels (owner k) := by
    simp only [owner, dif_pos hk]
    exact (covers k hk).choose_spec
  let x (k : ℕ) := X (owner k) + (panel (owner k)).x k
  let y (k : ℕ) := Y (owner k) + (panel (owner k)).y k
  let turn (k : ℕ) := (panel (owner k)).rot k
  apply Oblongs314229.tiles_of_packing positive A x y turn
  · intro k hk
    have a := (panel (owner k)).fit k (owned k hk)
    have b := fits (owner k)
    dsimp only [x, y, turn]
    omega
  · intro k hk l hl ne
    dsimp only [x, y, turn]
    by_cases eq : owner k = owner l
    · have hl' : l ∈ labels (owner k) := eq.symm ▸ owned l hl
      have sameX := congrArg (fun i => (panel i).x l) eq.symm
      have sameY := congrArg (fun i => (panel i).y l) eq.symm
      have sameTurn := congrArg (fun i => (panel i).rot l) eq.symm
      have offsetX := congrArg X eq.symm
      have offsetY := congrArg Y eq.symm
      simp only [sameX, sameY, sameTurn, offsetX, offsetY]
      rcases (panel (owner k)).sep k (owned k hk) l hl' ne with h|h|h|h <;> omega
    · obtain ⟨kx,ky⟩ := (panel (owner k)).fit k (owned k hk)
      obtain ⟨lx,ly⟩ := (panel (owner l)).fit l (owned l hl)
      rcases separated _ _ eq with h|h|h|h <;> omega
  · exact area

private inductive Panel
  | left | bottom | right | top | center
  deriving Inhabited

/-- A five-panel windmill tiles a square when its four outside arms and
central rectangle have compatible dimensions and disjoint raw labels. -/
theorem windmill_tiles {A B C D E : Finset ℕ} {c b g q r t : ℕ}
    (left : RectPacking A c (b+q)) (bottom : RectPacking B (g+r) b)
    (right : RectPacking C r (t+q)) (top : RectPacking D (c+g) t)
    (center : RectPacking E g q)
    (ab : Disjoint A B) (abc : Disjoint (A ∪ B) C)
    (abcd : Disjoint ((A ∪ B) ∪ C) D) (abcde : Disjoint (((A ∪ B) ∪ C) ∪ D) E)
    (square : c+g+r = b+q+t) (positive : 0 < c+g+r) :
    Tiles ((((A ∪ B) ∪ C) ∪ D) ∪ E) := by
  let labels : Panel → Finset ℕ
    | .left => A | .bottom => B | .right => C | .top => D | .center => E
  let X : Panel → ℕ
    | .left => 0 | .bottom => c | .right => c+g | .top => 0 | .center => c
  let Y : Panel → ℕ
    | .left => 0 | .bottom => 0 | .right => b | .top => b+q | .center => b
  let W : Panel → ℕ
    | .left => c | .bottom => g+r | .right => r | .top => c+g | .center => g
  let H : Panel → ℕ
    | .left => b+q | .bottom => b | .right => t+q | .top => t | .center => q
  apply tiles_of_panels _ (c+g+r) labels X Y W H
  · intro i
    cases i with
    | left => exact left
    | bottom => exact bottom
    | right => exact right
    | top => exact top
    | center => exact center
  · intro k hk
    simp only [Finset.mem_union] at hk
    rcases hk with (((ha|hb)|hc)|hd)|he
    · exact ⟨.left, ha⟩
    · exact ⟨.bottom, hb⟩
    · exact ⟨.right, hc⟩
    · exact ⟨.top, hd⟩
    · exact ⟨.center, he⟩
  · intro i
    cases i <;> dsimp only [X,Y,W,H] <;> omega
  · intro i j dij
    cases i <;> cases j <;> first | exact (dij rfl).elim | (dsimp only [X,Y,W,H]; omega)
  · rw [Finset.sum_union abcde, Finset.sum_union abcd, Finset.sum_union abc,
      Finset.sum_union ab, left.area, bottom.area, right.area, top.area, center.area]
    calc
      _ = (c+g+r)*(b+q+t) := by ring
      _ = _ := by rw [← square]
  · exact positive

#print axioms windmill_tiles

end W101.CrossSquares
