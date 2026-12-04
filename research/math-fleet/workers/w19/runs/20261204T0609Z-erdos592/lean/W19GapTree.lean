import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Setoid.Basic

/-!
Finite ordered trees from a prescribed sequence of gap heights.

There are `n + 1` ordered leaves and `n` gaps. At level `h`, a gap separates
two blocks precisely when its height is greater than `h`. A leaf's block
code counts the separating gaps to its left. These definitions give nested
convex partitions and recover each prescribed gap as an adjacent merge
height. They make no assertion about adaptive game realizations or ordinal
partition relations.
-/

namespace W19GapTree

variable {n : ℕ}

/-- The gaps still separating blocks at level `h` before leaf `i`. -/
def levelCuts (g : Fin n → ℕ) (h : ℕ) (i : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun a => a.val < i.val ∧ h < g a

/-- The zero-based block number of a leaf at a chosen level. -/
def levelCode (g : Fin n → ℕ) (h : ℕ) (i : Fin (n + 1)) : ℕ :=
  (levelCuts g h i).card

@[simp] theorem mem_levelCuts (g : Fin n → ℕ) (h : ℕ)
    (i : Fin (n + 1)) (a : Fin n) :
    a ∈ levelCuts g h i ↔ a.val < i.val ∧ h < g a := by
  simp [levelCuts]

theorem levelCuts_mono (g : Fin n → ℕ) (h : ℕ)
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    levelCuts g h i ⊆ levelCuts g h j := by
  intro a ha
  obtain ⟨hai, hag⟩ := (mem_levelCuts g h i a).mp ha
  exact (mem_levelCuts g h j a).mpr ⟨lt_of_lt_of_le hai hij, hag⟩

/-- Block codes respect the left-to-right order at every level. -/
theorem levelCode_mono (g : Fin n → ℕ) (h : ℕ) :
    Monotone (levelCode g h) := by
  intro i j hij
  exact Finset.card_le_card (levelCuts_mono g h hij)

/-- Two ordered leaves share a block exactly when all gaps between them
have merged by that level. -/
theorem levelCode_eq_iff (g : Fin n → ℕ) (h : ℕ)
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    levelCode g h i = levelCode g h j ↔
      ∀ a : Fin n, i.val ≤ a.val → a.val < j.val → g a ≤ h := by
  constructor
  · intro heq a hia haj
    have hsets : levelCuts g h i = levelCuts g h j :=
      Finset.eq_of_subset_of_card_le (levelCuts_mono g h hij) (le_of_eq heq.symm)
    by_contra hga
    have ha : a ∈ levelCuts g h j :=
      (mem_levelCuts g h j a).mpr ⟨haj, lt_of_not_ge hga⟩
    rw [← hsets] at ha
    exact (not_lt_of_ge hia) ((mem_levelCuts g h i a).mp ha).1
  · intro hall
    apply congrArg Finset.card
    apply Finset.Subset.antisymm (levelCuts_mono g h hij)
    intro a ha
    obtain ⟨haj, hag⟩ := (mem_levelCuts g h j a).mp ha
    apply (mem_levelCuts g h i a).mpr
    refine ⟨?_, hag⟩
    by_contra hai
    exact (not_lt_of_ge (hall a (le_of_not_gt hai) haj)) hag

/-- The gaps between two leaves, with an empty interval permitted. -/
def gapInterval (i j : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun a => i.val ≤ a.val ∧ a.val < j.val

@[simp] theorem mem_gapInterval (i j : Fin (n + 1)) (a : Fin n) :
    a ∈ gapInterval i j ↔ i.val ≤ a.val ∧ a.val < j.val := by
  simp [gapInterval]

/-- Maximum gap height in an interval; zero for the empty interval. -/
def intervalMax (g : Fin n → ℕ) (i j : Fin (n + 1)) : ℕ :=
  (gapInterval i j).sup g

theorem intervalMax_le_iff (g : Fin n → ℕ) (h : ℕ)
    (i j : Fin (n + 1)) :
    intervalMax g i j ≤ h ↔
      ∀ a : Fin n, i.val ≤ a.val → a.val < j.val → g a ≤ h := by
  simp only [intervalMax, Finset.sup_le_iff, mem_gapInterval, and_imp]

/-- The interval maximum is exactly the first level where two leaves merge. -/
theorem levelCode_eq_iff_intervalMax (g : Fin n → ℕ) (h : ℕ)
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    levelCode g h i = levelCode g h j ↔ intervalMax g i j ≤ h :=
  (levelCode_eq_iff g h hij).trans (intervalMax_le_iff g h i j).symm

/-- Increasing the level can merge blocks but cannot separate them. -/
theorem levelCode_eq_of_le (g : Fin n → ℕ) {h k : ℕ} (hhk : h ≤ k)
    {i j : Fin (n + 1)} (hij : levelCode g h i = levelCode g h j) :
    levelCode g k i = levelCode g k j := by
  rcases le_total i j with hle | hle
  · apply (levelCode_eq_iff g k hle).mpr
    intro a hia haj
    exact ((levelCode_eq_iff g h hle).mp hij a hia haj).trans hhk
  · apply Eq.symm
    apply (levelCode_eq_iff g k hle).mpr
    intro a hja hai
    exact ((levelCode_eq_iff g h hle).mp hij.symm a hja hai).trans hhk

/-- The equivalence relation defining the partition at a level. -/
def levelPartition (g : Fin n → ℕ) (h : ℕ) : Setoid (Fin (n + 1)) :=
  Setoid.ker (levelCode g h)

theorem levelPartition_nested (g : Fin n → ℕ) {h k : ℕ} (hhk : h ≤ k) :
    levelPartition g h ≤ levelPartition g k := by
  intro i j hij
  exact levelCode_eq_of_le g hhk hij

/-- Every block is an interval in the leaf order. -/
theorem block_convex (g : Fin n → ℕ) (h : ℕ)
    {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k)
    (hik : levelCode g h i = levelCode g h k) :
    levelCode g h i = levelCode g h j ∧ levelCode g h j = levelCode g h k := by
  have hleft := levelCode_mono g h hij
  have hright := levelCode_mono g h hjk
  omega

/-- Positive gap heights make the level-zero codes strictly increasing. -/
theorem levelCode_zero_strictMono (g : Fin n → ℕ) (hpos : ∀ a, 1 ≤ g a) :
    StrictMono (levelCode g 0) := by
  intro i j hij
  have hle := levelCode_mono g 0 (le_of_lt hij)
  have hne : levelCode g 0 i ≠ levelCode g 0 j := by
    intro heq
    have hi : i.val < n := by
      have hj := j.isLt
      change i.val < j.val at hij
      omega
    let a : Fin n := ⟨i.val, hi⟩
    have hga : g a ≤ 0 :=
      (levelCode_eq_iff g 0 (le_of_lt hij)).mp heq a le_rfl hij
    have hp := hpos a
    omega
  omega

theorem levelCode_zero_injective (g : Fin n → ℕ) (hpos : ∀ a, 1 ≤ g a) :
    Function.Injective (levelCode g 0) :=
  (levelCode_zero_strictMono g hpos).injective

/-- A common upper bound for the gaps gives a single top-level block. -/
theorem levelCode_top (g : Fin n → ℕ) (K : ℕ) (hbound : ∀ a, g a ≤ K)
    (i : Fin (n + 1)) : levelCode g K i = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  exact (not_lt_of_ge (hbound a)) ((mem_levelCuts g K i a).mp ha).2

/-- Adjacent leaves recover the original prescribed gap height. -/
theorem adjacent_intervalMax (g : Fin n → ℕ) (a : Fin n) :
    intervalMax g a.castSucc a.succ = g a := by
  have hset : gapInterval a.castSucc a.succ = {a} := by
    ext b
    rw [mem_gapInterval, Finset.mem_singleton]
    change (a.val ≤ b.val ∧ b.val < a.val + 1) ↔ b = a
    constructor
    · intro hb
      apply Fin.ext
      omega
    · rintro rfl
      exact ⟨le_rfl, Nat.lt_succ_self _⟩
  simp [intervalMax, hset]

theorem adjacent_levelCode_eq_iff (g : Fin n → ℕ) (h : ℕ) (a : Fin n) :
    levelCode g h a.castSucc = levelCode g h a.succ ↔ g a ≤ h := by
  rw [levelCode_eq_iff_intervalMax g h (by change a.val ≤ a.val + 1; omega)]
  rw [adjacent_intervalMax]

end W19GapTree
