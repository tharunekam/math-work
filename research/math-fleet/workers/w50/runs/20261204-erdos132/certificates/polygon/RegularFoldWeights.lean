import Mathlib.Data.Fintype.Card

namespace Erdos132.RegularFoldWeights

/-- This is definitionally the index type Fin (RegularChordOrder.count n p). -/
abbrev Row (n p : ℕ) := Fin ((n + 2 - p) / 2)

def foldIndex (n p k : ℕ) : ℕ := min k (n - (k+p))

def foldExponent (n p k : ℕ) : ℕ :=
  let a := (2*k+p) % (2*n)
  min a (2*n-a)

def rowFiber (n p i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun k => foldIndex n p k.val = i)

def exponentFiber (n p e : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun k => foldExponent n p k.val = e)

def internalRowFiber (n i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun k => k.val ≠ 0 ∧ foldIndex n 0 k.val = i)

def internalExponentFiber (n e : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun k => k.val ≠ 0 ∧ foldExponent n 0 k.val = e)

theorem fold_bound {n p k : ℕ} (hp : p ≤ 1) (hk : k < n) :
    2 * foldIndex n p k + p ≤ n := by
  unfold foldIndex
  by_cases h : k ≤ n-(k+p)
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right (show n-(k+p) ≤ k by omega)]
    omega

theorem folded_exponent_eq {n p k : ℕ} (hp : p ≤ 1) (hk : k < n) :
    foldExponent n p k = 2 * foldIndex n p k + p := by
  unfold foldExponent foldIndex
  rw [Nat.mod_eq_of_lt (show 2*k+p < 2*n by omega)]
  by_cases h : k ≤ n-(k+p)
  · rw [min_eq_left h, min_eq_left (show 2*k+p ≤ 2*n-(2*k+p) by omega)]
  · rw [min_eq_right (show n-(k+p) ≤ k by omega),
      min_eq_right (show 2*n-(2*k+p) ≤ 2*k+p by omega)]
    omega

theorem fold_eq_iff {n p k i : ℕ} (hp : p ≤ 1) (hk : k < n)
    (hi : 2*i+p ≤ n) :
    foldIndex n p k = i ↔ k = i ∨ k+i+p = n := by
  unfold foldIndex
  by_cases h : k ≤ n-(k+p)
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right (show n-(k+p) ≤ k by omega)]
    omega

theorem fold_row_lt {n p k : ℕ} (hp : p ≤ 1) (hk : k < n) :
    foldIndex n p k < (n+2-p)/2 := by
  have hb := fold_bound hp hk
  omega

/-- The endpoint exponent zero has a single index because n is excluded
from Fin n. At the opposite endpoint the two reflected indices coincide. -/
theorem row_card_at {n p i : ℕ} (hn : 2 ≤ n) (hp : p ≤ 1) (hv : 2*i+p ≤ n) :
    (rowFiber n p i).card = if 2*i+p = 0 ∨ 2*i+p = n then 1 else 2 := by
  let a : Fin n := ⟨i, by omega⟩
  by_cases hend : 2*i+p = 0 ∨ 2*i+p = n
  · have singleton : rowFiber n p i = {a} := by
      ext k
      simp only [rowFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [fold_eq_iff hp k.isLt hv]
      constructor
      · intro hm
        apply Fin.ext
        change k.val = i
        have hk := k.isLt
        omega
      · rintro rfl
        exact Or.inl rfl
    rw [if_pos hend, singleton, Finset.card_singleton]
  · have hpositive : 0 < i+p := by omega
    let b : Fin n := ⟨n-(i+p), by omega⟩
    have hab : a ≠ b := by
      intro h
      have eq := congrArg (fun x : Fin n => x.val) h
      change i = n-(i+p) at eq
      omega
    have pair : rowFiber n p i = {a,b} := by
      ext k
      simp only [rowFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [fold_eq_iff hp k.isLt hv]
      constructor
      · rintro (hk | hk)
        · left
          exact Fin.ext hk
        · right
          apply Fin.ext
          change k.val = n-(i+p)
          omega
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · right
          change n-(i+p)+i+p = n
          omega
    rw [if_neg hend, pair]
    simp [hab]

theorem cross_row_card {n p : ℕ} (hn : 2 ≤ n) (hp : p ≤ 1) (i : Row n p) :
    (rowFiber n p i.val).card =
      if (i.val = 0 ∧ p = 0) ∨ 2*i.val+p = n then 1 else 2 := by
  have hi := i.isLt
  change i.val < (n+2-p)/2 at hi
  have hv : 2*i.val+p ≤ n := by omega
  have hzero : 2*i.val+p = 0 ↔ i.val = 0 ∧ p = 0 := by omega
  simpa only [hzero] using row_card_at hn hp hv

theorem exponent_card {n p : ℕ} (hn : 2 ≤ n) (hp : p ≤ 1) (e : ℕ) :
    (exponentFiber n p e).card =
      if e ≤ n ∧ e % 2 = p then (if e = 0 ∨ e = n then 1 else 2) else 0 := by
  by_cases ok : e ≤ n ∧ e % 2 = p
  · have he := ok.1
    have parity := ok.2
    have heq : 2*(e/2)+p = e := by omega
    have members : exponentFiber n p e = rowFiber n p (e/2) := by
      ext k
      simp only [exponentFiber, rowFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [folded_exponent_eq hp k.isLt]
      omega
    rw [if_pos ok, members, row_card_at hn hp (show 2*(e/2)+p ≤ n by omega), heq]
  · have empty : exponentFiber n p e = ∅ := by
      ext k
      constructor
      · intro h
        exfalso
        have hraw : foldExponent n p k.val = e := (Finset.mem_filter.mp h).2
        rw [folded_exponent_eq hp k.isLt] at hraw
        have hb := fold_bound hp k.isLt
        apply ok
        constructor <;> omega
      · simp
    rw [if_neg ok, empty, Finset.card_empty]

theorem internal_row_card {n : ℕ} (hn : 2 ≤ n) (i : Fin (n/2)) :
    (internalRowFiber n (i.val+1)).card =
      if 2*(i.val+1) = n then 1 else 2 := by
  have hi := i.isLt
  have hv : 2*(i.val+1)+0 ≤ n := by omega
  have members : internalRowFiber n (i.val+1) = rowFiber n 0 (i.val+1) := by
    ext k
    simp only [internalRowFiber, rowFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_, h⟩
      intro hzero
      have hf : foldIndex n 0 k.val = 0 := by simp [foldIndex, hzero]
      omega
  rw [members]
  have hzero : ¬ 2*(i.val+1) = 0 := by omega
  simpa only [Nat.add_zero, hzero, false_or] using row_card_at hn (by decide : 0 ≤ 1) hv

theorem internal_exponent_card {n : ℕ} (hn : 2 ≤ n) (e : ℕ) :
    (internalExponentFiber n e).card =
      if 0 < e ∧ e ≤ n ∧ e%2 = 0 then (if e = n then 1 else 2) else 0 := by
  by_cases he : e = 0
  · subst e
    have empty : internalExponentFiber n 0 = ∅ := by
      ext k
      constructor
      · intro h
        exfalso
        have both := (Finset.mem_filter.mp h).2
        have hv : foldExponent n 0 k.val = 0 := both.2
        rw [folded_exponent_eq (by decide : 0 ≤ 1) k.isLt] at hv
        have hfold : foldIndex n 0 k.val = 0 := by omega
        have hcases := (fold_eq_iff (i := 0) (by decide : 0 ≤ 1) k.isLt
          (show 2*0+0 ≤ n by omega)).mp hfold
        have hk := k.isLt
        have hne : k.val ≠ 0 := both.1
        omega
      · simp
    simp [empty]
  · have eq : internalExponentFiber n e = exponentFiber n 0 e := by
      ext k
      simp only [internalExponentFiber, exponentFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_,h⟩
        intro hk
        apply he
        simpa [foldExponent, hk] using h.symm
    have hpos : 0 < e := by omega
    rw [eq, exponent_card hn (by decide : 0 ≤ 1)]
    simp [hpos, he]

end Erdos132.RegularFoldWeights
#print axioms Erdos132.RegularFoldWeights.folded_exponent_eq
#print axioms Erdos132.RegularFoldWeights.cross_row_card
#print axioms Erdos132.RegularFoldWeights.exponent_card
#print axioms Erdos132.RegularFoldWeights.internal_row_card
#print axioms Erdos132.RegularFoldWeights.internal_exponent_card
