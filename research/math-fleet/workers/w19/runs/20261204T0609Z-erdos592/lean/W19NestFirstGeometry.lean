import W19GapTree

/-!
Exact interval maxima under concatenation of two finite physical gap words.

The final leaf of the left word is the initial leaf of the right word.
Intervals entirely on one side retain their old maximum; a crossing interval
has the maximum of its two pieces. In particular an arbitrarily long first
host can be followed by ordinary adjacent gaps, without assuming that all
gaps inside the host are equal. These are purely finite ordered-tree facts.
-/

namespace W19NestFirstGeometry

open W19GapTree

variable {m n : ℕ}

def joinGaps (g : Fin m → ℕ) (f : Fin n → ℕ) : Fin (m + n) → ℕ :=
  Fin.addCases g f

def leftLeaf (n : ℕ) : Fin (m + 1) ↪o Fin (m + n + 1) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨i.val, by have := i.isLt; omega⟩)
    (fun _ _ h => h)

def rightLeaf (m : ℕ) : Fin (n + 1) ↪o Fin (m + n + 1) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨m + i.val, by have := i.isLt; omega⟩)
    (fun _ _ h => Nat.add_lt_add_left h m)

@[simp] theorem leftLeaf_val (n : ℕ) (i : Fin (m + 1)) : (leftLeaf n i).val = i.val := rfl

@[simp] theorem rightLeaf_val (m : ℕ) (i : Fin (n + 1)) :
    (rightLeaf m i).val = m + i.val := rfl

theorem seam (m n : ℕ) : leftLeaf n (Fin.last m) = rightLeaf m (0 : Fin (n + 1)) := by
  apply Fin.ext
  simp

/-- A bound on a joined interval is exactly the pair of bounds on its
left- and right-word gap positions, including empty intersections. -/
theorem join_interval_le_iff (g : Fin m → ℕ) (f : Fin n → ℕ)
    (i j : Fin (m + n + 1)) (h : ℕ) :
    intervalMax (joinGaps g f) i j ≤ h ↔
      (∀ a : Fin m, i.val ≤ a.val → a.val < j.val → g a ≤ h) ∧
      (∀ b : Fin n, i.val ≤ m + b.val → m + b.val < j.val → f b ≤ h) := by
  rw [intervalMax_le_iff]
  constructor
  · intro hall
    constructor
    · intro a hia haj
      simpa only [joinGaps, Fin.addCases_left] using hall (Fin.castAdd n a) hia haj
    · intro b hib hbj
      simpa only [joinGaps, Fin.addCases_right] using hall (Fin.natAdd m b) hib hbj
  · rintro ⟨hleft, hright⟩ a
    refine Fin.addCases (fun b hb₁ hb₂ => ?_) (fun b hb₁ hb₂ => ?_) a
    · simpa only [joinGaps, Fin.addCases_left] using hleft b hb₁ hb₂
    · simpa only [joinGaps, Fin.addCases_right] using hright b hb₁ hb₂

theorem gap_le_intervalMax (g : Fin m → ℕ) (i j : Fin (m + 1))
    (a : Fin m) (hia : i.val ≤ a.val) (haj : a.val < j.val) :
    g a ≤ intervalMax g i j :=
  Finset.le_sup ((mem_gapInterval i j a).mpr ⟨hia, haj⟩)

theorem intervalMax_left (g : Fin m → ℕ) (f : Fin n → ℕ) (i j : Fin (m + 1)) :
    intervalMax (joinGaps g f) (leftLeaf n i) (leftLeaf n j) = intervalMax g i j := by
  apply le_antisymm
  · apply (join_interval_le_iff _ _ _ _ _).mpr
    refine ⟨gap_le_intervalMax g i j, ?_⟩
    intro b _ hbj
    change m + b.val < j.val at hbj
    have hj := j.isLt
    omega
  · apply (intervalMax_le_iff _ _ _ _).mpr
    exact ((join_interval_le_iff g f (leftLeaf n i) (leftLeaf n j) _).mp le_rfl).1

theorem intervalMax_right (g : Fin m → ℕ) (f : Fin n → ℕ) (i j : Fin (n + 1)) :
    intervalMax (joinGaps g f) (rightLeaf m i) (rightLeaf m j) = intervalMax f i j := by
  apply le_antisymm
  · apply (join_interval_le_iff _ _ _ _ _).mpr
    constructor
    · intro a hia _
      change m + i.val ≤ a.val at hia
      have ha := a.isLt
      omega
    · intro b hib hbj
      change m + i.val ≤ m + b.val at hib
      change m + b.val < m + j.val at hbj
      exact gap_le_intervalMax f i j b (by omega) (by omega)
  · apply (intervalMax_le_iff _ _ _ _).mpr
    intro b hib hbj
    exact ((join_interval_le_iff g f (rightLeaf m i) (rightLeaf m j) _).mp le_rfl).2 b
      (Nat.add_le_add_left hib m) (Nat.add_lt_add_left hbj m)

/-- A host crossing any phase boundary has the maximum of its two
contributions. The statement permits both empty left and empty right parts. -/
theorem intervalMax_cross (g : Fin m → ℕ) (f : Fin n → ℕ)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    intervalMax (joinGaps g f) (leftLeaf n i) (rightLeaf m j) =
      max (intervalMax g i (Fin.last m)) (intervalMax f 0 j) := by
  apply le_antisymm
  · apply (join_interval_le_iff _ _ _ _ _).mpr
    constructor
    · intro a hia _
      exact (gap_le_intervalMax g i (Fin.last m) a hia a.isLt).trans (le_max_left _ _)
    · intro b _ hbj
      change m + b.val < m + j.val at hbj
      exact (gap_le_intervalMax f 0 j b (Nat.zero_le _) (by omega)).trans (le_max_right _ _)
  · apply max_le
    · apply (intervalMax_le_iff _ _ _ _).mpr
      intro a hia _
      apply ((join_interval_le_iff g f (leftLeaf n i) (rightLeaf m j) _).mp le_rfl).1 a hia
      change a.val < m + j.val
      have ha := a.isLt
      omega
    · apply (intervalMax_le_iff _ _ _ _).mpr
      intro b _ hbj
      apply ((join_interval_le_iff g f (leftLeaf n i) (rightLeaf m j) _).mp le_rfl).2 b
      · change i.val ≤ m + b.val
        have hi := i.isLt
        omega
      · exact Nat.add_lt_add_left hbj m

theorem left_adjacent (g : Fin m → ℕ) (f : Fin n → ℕ) (a : Fin m) :
    intervalMax (joinGaps g f) (leftLeaf n a.castSucc) (leftLeaf n a.succ) = g a := by
  rw [intervalMax_left, adjacent_intervalMax]

theorem right_adjacent (g : Fin m → ℕ) (f : Fin n → ℕ) (a : Fin n) :
    intervalMax (joinGaps g f) (rightLeaf m a.castSucc) (rightLeaf m a.succ) = f a := by
  rw [intervalMax_right, adjacent_intervalMax]

def wholeMax (g : Fin m → ℕ) : ℕ := intervalMax g 0 (Fin.last m)

theorem wholeMax_join (g : Fin m → ℕ) (f : Fin n → ℕ) :
    wholeMax (joinGaps g f) = max (wholeMax g) (wholeMax f) :=
  intervalMax_cross g f 0 (Fin.last n)

theorem first_host (g : Fin m → ℕ) (f : Fin n → ℕ) :
    intervalMax (joinGaps g f) (leftLeaf n 0) (rightLeaf m 0) = wholeMax g := by
  rw [← seam m n, intervalMax_left]
  rfl

end W19NestFirstGeometry
