import Refinements

namespace W101.CrossSquares

open OMA.S_mo_314229

/-- Disjoint physical panels whose areas fill a rectangle give a packing of
the original oblongs. The owner chooses one panel for each retained label. -/
private noncomputable def rectOfPanels {I : Type} [Inhabited I]
    (A : Finset ℕ) (width height : ℕ) (labels : I → Finset ℕ)
    (X Y W H : I → ℕ) (panel : ∀ i, RectPacking (labels i) (W i) (H i))
    (covers : ∀ k ∈ A, ∃ i, k ∈ labels i)
    (fits : ∀ i, X i + W i ≤ width ∧ Y i + H i ≤ height)
    (separated : ∀ i j : I, i ≠ j →
      X i + W i ≤ X j ∨ X j + W j ≤ X i ∨
      Y i + H i ≤ Y j ∨ Y j + H j ≤ Y i)
    (area : ∑ k ∈ A, k * (k+1) = width*height) : RectPacking A width height := by
  classical
  let owner (k : ℕ) : I := if hk : k ∈ A then (covers k hk).choose else default
  have owned (k : ℕ) (hk : k ∈ A) : k ∈ labels (owner k) := by
    simp only [owner, dif_pos hk]
    exact (covers k hk).choose_spec
  let x (k : ℕ) := X (owner k) + (panel (owner k)).x k
  let y (k : ℕ) := Y (owner k) + (panel (owner k)).y k
  let rot (k : ℕ) := (panel (owner k)).rot k
  have coordinates {i : I} {k : ℕ} (eq : owner k = i) :
      x k = X i + (panel i).x k ∧
      y k = Y i + (panel i).y k ∧ rot k = (panel i).rot k := by
    subst i
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨x, y, rot, ?_, ?_, area⟩
  · intro k hk
    have hp := (panel (owner k)).fit k (owned k hk)
    have hf := fits (owner k)
    dsimp only [x, y, rot]
    omega
  · intro k hk l hl ne
    by_cases eq : owner k = owner l
    · have hk' : k ∈ labels (owner l) := eq ▸ owned k hk
      obtain ⟨xk, yk, rk⟩ := coordinates (k := k) eq
      obtain ⟨xl, yl, rl⟩ := coordinates (k := l) (i := owner l) rfl
      rw [xk, yk, rk, xl, yl, rl]
      rcases (panel (owner l)).sep k hk' l (owned l hl) ne with h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
    · dsimp only [x, y, rot]
      obtain ⟨kx,ky⟩ := (panel (owner k)).fit k (owned k hk)
      obtain ⟨lx,ly⟩ := (panel (owner l)).fit l (owned l hl)
      rcases separated _ _ eq with h|h|h|h <;> omega

private inductive Slot
  | p0 | p1 | p2 | p3 | p4 | p5 | p6
  deriving Inhabited

/-- Assemble the seven panels of this irreducible floorplan with arbitrary natural grid spacings. -/
noncomputable def sevenSpiral {A B C D E F G : Finset ℕ} {a b c d e f g h : ℕ}
    (r0 : RectPacking A (a+b) (e))
    (r1 : RectPacking B (c) (e+f))
    (r2 : RectPacking C (d) (e+f+g))
    (r3 : RectPacking D (a) (f+g+h))
    (r4 : RectPacking E (b) (f))
    (r5 : RectPacking F (b+c) (g))
    (r6 : RectPacking G (b+c+d) (h))
    (d1 : Disjoint A B)
    (d2 : Disjoint (A ∪ B) C)
    (d3 : Disjoint ((A ∪ B) ∪ C) D)
    (d4 : Disjoint (((A ∪ B) ∪ C) ∪ D) E)
    (d5 : Disjoint ((((A ∪ B) ∪ C) ∪ D) ∪ E) F)
    (d6 : Disjoint (((((A ∪ B) ∪ C) ∪ D) ∪ E) ∪ F) G)
    : RectPacking ((((((A ∪ B) ∪ C) ∪ D) ∪ E) ∪ F) ∪ G) (a+b+c+d) (e+f+g+h) := by
  let labels : Slot → Finset ℕ
    | .p0 => A
    | .p1 => B
    | .p2 => C
    | .p3 => D
    | .p4 => E
    | .p5 => F
    | .p6 => G
  let X : Slot → ℕ
    | .p0 => 0
    | .p1 => a+b
    | .p2 => a+b+c
    | .p3 => 0
    | .p4 => a
    | .p5 => a
    | .p6 => a
  let Y : Slot → ℕ
    | .p0 => 0
    | .p1 => 0
    | .p2 => 0
    | .p3 => e
    | .p4 => e
    | .p5 => e+f
    | .p6 => e+f+g
  let W : Slot → ℕ
    | .p0 => a+b
    | .p1 => c
    | .p2 => d
    | .p3 => a
    | .p4 => b
    | .p5 => b+c
    | .p6 => b+c+d
  let H : Slot → ℕ
    | .p0 => e
    | .p1 => e+f
    | .p2 => e+f+g
    | .p3 => f+g+h
    | .p4 => f
    | .p5 => g
    | .p6 => h
  apply rectOfPanels _ _ _ labels X Y W H
  · intro i
    cases i with
    | p0 => exact r0
    | p1 => exact r1
    | p2 => exact r2
    | p3 => exact r3
    | p4 => exact r4
    | p5 => exact r5
    | p6 => exact r6
  · intro k hk
    simp only [Finset.mem_union] at hk
    rcases hk with ((((((h0|h1)|h2)|h3)|h4)|h5)|h6)
    · exact ⟨.p0, h0⟩
    · exact ⟨.p1, h1⟩
    · exact ⟨.p2, h2⟩
    · exact ⟨.p3, h3⟩
    · exact ⟨.p4, h4⟩
    · exact ⟨.p5, h5⟩
    · exact ⟨.p6, h6⟩
  · intro i
    cases i <;> dsimp only [X, Y, W, H] <;> omega
  · intro i j hij
    cases i <;> cases j <;> first | exact (hij rfl).elim | (dsimp only [X, Y, W, H]; omega)
  · rw [Finset.sum_union d6, Finset.sum_union d5, Finset.sum_union d4,
      Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1,
      r0.area, r1.area, r2.area, r3.area, r4.area, r5.area, r6.area]
    ring

#print axioms sevenSpiral

/-- Assemble the seven panels of this irreducible floorplan with arbitrary natural grid spacings. -/
noncomputable def sevenStagger {A B C D E F G : Finset ℕ} {a b c d e f g h : ℕ}
    (r0 : RectPacking A (a+b) (e))
    (r1 : RectPacking B (c+d) (e+f))
    (r2 : RectPacking C (a) (f+g))
    (r3 : RectPacking D (b) (f))
    (r4 : RectPacking E (b+c) (g))
    (r5 : RectPacking F (d) (g+h))
    (r6 : RectPacking G (a+b+c) (h))
    (d1 : Disjoint A B)
    (d2 : Disjoint (A ∪ B) C)
    (d3 : Disjoint ((A ∪ B) ∪ C) D)
    (d4 : Disjoint (((A ∪ B) ∪ C) ∪ D) E)
    (d5 : Disjoint ((((A ∪ B) ∪ C) ∪ D) ∪ E) F)
    (d6 : Disjoint (((((A ∪ B) ∪ C) ∪ D) ∪ E) ∪ F) G)
    : RectPacking ((((((A ∪ B) ∪ C) ∪ D) ∪ E) ∪ F) ∪ G) (a+b+c+d) (e+f+g+h) := by
  let labels : Slot → Finset ℕ
    | .p0 => A
    | .p1 => B
    | .p2 => C
    | .p3 => D
    | .p4 => E
    | .p5 => F
    | .p6 => G
  let X : Slot → ℕ
    | .p0 => 0
    | .p1 => a+b
    | .p2 => 0
    | .p3 => a
    | .p4 => a
    | .p5 => a+b+c
    | .p6 => 0
  let Y : Slot → ℕ
    | .p0 => 0
    | .p1 => 0
    | .p2 => e
    | .p3 => e
    | .p4 => e+f
    | .p5 => e+f
    | .p6 => e+f+g
  let W : Slot → ℕ
    | .p0 => a+b
    | .p1 => c+d
    | .p2 => a
    | .p3 => b
    | .p4 => b+c
    | .p5 => d
    | .p6 => a+b+c
  let H : Slot → ℕ
    | .p0 => e
    | .p1 => e+f
    | .p2 => f+g
    | .p3 => f
    | .p4 => g
    | .p5 => g+h
    | .p6 => h
  apply rectOfPanels _ _ _ labels X Y W H
  · intro i
    cases i with
    | p0 => exact r0
    | p1 => exact r1
    | p2 => exact r2
    | p3 => exact r3
    | p4 => exact r4
    | p5 => exact r5
    | p6 => exact r6
  · intro k hk
    simp only [Finset.mem_union] at hk
    rcases hk with ((((((h0|h1)|h2)|h3)|h4)|h5)|h6)
    · exact ⟨.p0, h0⟩
    · exact ⟨.p1, h1⟩
    · exact ⟨.p2, h2⟩
    · exact ⟨.p3, h3⟩
    · exact ⟨.p4, h4⟩
    · exact ⟨.p5, h5⟩
    · exact ⟨.p6, h6⟩
  · intro i
    cases i <;> dsimp only [X, Y, W, H] <;> omega
  · intro i j hij
    cases i <;> cases j <;> first | exact (hij rfl).elim | (dsimp only [X, Y, W, H]; omega)
  · rw [Finset.sum_union d6, Finset.sum_union d5, Finset.sum_union d4,
      Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1,
      r0.area, r1.area, r2.area, r3.area, r4.area, r5.area, r6.area]
    ring

#print axioms sevenStagger

end W101.CrossSquares
