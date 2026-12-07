import Std

/-! The sixteen types are the disjointness quotient of the extremal D3 separators.
A nonnegative multiplicity vector is exactly a sequence up to reordering.
The twenty-four physical vertices of the smallest proper blow-up give the
regular weighting that forces equality in every neighbourhood inequality. -/
namespace ExtremalD3
set_option maxHeartbeats 4000000

structure Counts where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  v8 : Nat
  v9 : Nat
  v10 : Nat
  v11 : Nat
  v12 : Nat
  v13 : Nat
  v14 : Nat
  v15 : Nat

def total (c : Counts) : Nat := c.v0 + c.v1 + c.v2 + c.v3 + c.v4 + c.v5 + c.v6 + c.v7 + c.v8 + c.v9 + c.v10 + c.v11 + c.v12 + c.v13 + c.v14 + c.v15

def row0 (c : Counts) : Nat := c.v4 + c.v5 + c.v8 + c.v9 + c.v13
def row1 (c : Counts) : Nat := c.v8 + c.v9 + c.v10 + c.v13 + c.v15
def row2 (c : Counts) : Nat := c.v7 + c.v8 + c.v9 + c.v10 + c.v15
def row3 (c : Counts) : Nat := c.v9 + c.v10 + c.v12 + c.v13 + c.v14 + c.v15
def row4 (c : Counts) : Nat := c.v0 + c.v7 + c.v10 + c.v12 + c.v15
def row5 (c : Counts) : Nat := c.v0 + c.v11 + c.v12 + c.v14 + c.v15
def row6 (c : Counts) : Nat := c.v11 + c.v12 + c.v13 + c.v14 + c.v15
def row7 (c : Counts) : Nat := c.v2 + c.v4 + c.v11 + c.v13 + c.v14
def row8 (c : Counts) : Nat := c.v0 + c.v1 + c.v2 + c.v11 + c.v12 + c.v14
def row9 (c : Counts) : Nat := c.v0 + c.v1 + c.v2 + c.v3 + c.v11
def row10 (c : Counts) : Nat := c.v1 + c.v2 + c.v3 + c.v4 + c.v11
def row11 (c : Counts) : Nat := c.v5 + c.v6 + c.v7 + c.v8 + c.v9 + c.v10
def row12 (c : Counts) : Nat := c.v3 + c.v4 + c.v5 + c.v6 + c.v8
def row13 (c : Counts) : Nat := c.v0 + c.v1 + c.v3 + c.v6 + c.v7
def row14 (c : Counts) : Nat := c.v3 + c.v5 + c.v6 + c.v7 + c.v8
def row15 (c : Counts) : Nat := c.v1 + c.v2 + c.v3 + c.v4 + c.v5 + c.v6

def rows (c : Counts) : List Nat := [row0 c, row1 c, row2 c, row3 c, row4 c, row5 c, row6 c, row7 c, row8 c, row9 c, row10 c, row11 c, row12 c, row13 c, row14 c, row15 c]
def physicalRows (c : Counts) : List Nat := [row0 c, row0 c, row1 c, row2 c, row3 c, row3 c, row4 c, row4 c, row5 c, row6 c, row7 c, row7 c, row8 c, row8 c, row9 c, row10 c, row11 c, row11 c, row12 c, row13 c, row13 c, row14 c, row15 c, row15 c]

def labels : Array Nat := #[30, 156, 180, 204, 225, 1217, 1224, 1546, 1601, 1793, 1794, 2100, 2322, 2337, 2352, 2818]
def basis (j : Fin 16) : Counts := ⟨(if j.val = 0 then 1 else 0), (if j.val = 1 then 1 else 0), (if j.val = 2 then 1 else 0), (if j.val = 3 then 1 else 0), (if j.val = 4 then 1 else 0), (if j.val = 5 then 1 else 0), (if j.val = 6 then 1 else 0), (if j.val = 7 then 1 else 0), (if j.val = 8 then 1 else 0), (if j.val = 9 then 1 else 0), (if j.val = 10 then 1 else 0), (if j.val = 11 then 1 else 0), (if j.val = 12 then 1 else 0), (if j.val = 13 then 1 else 0), (if j.val = 14 then 1 else 0), (if j.val = 15 then 1 else 0)⟩

theorem row_table_is_disjointness : ∀ i j : Fin 16,
    ((rows (basis j))[i.val]?).getD 0 =
      (if (labels[i.val]! &&& labels[j.val]!) = 0 then 1 else 0) := by decide

private theorem sum_bound (xs : List Nat) (n : Nat) (h : ∀ a ∈ xs, a ≤ n) :
    xs.sum ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem all_equal (xs : List Nat) (n : Nat) (h : ∀ a ∈ xs, a ≤ n)
    (hs : xs.sum = xs.length * n) : ∀ a ∈ xs, a = n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ a ∈ xs, a ≤ n := fun a ha => h a (by simp [ha])
    have bound := sum_bound xs n ht
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul] at hs
    have ex : x = n := by omega
    have es : xs.sum = xs.length * n := by omega
    intro a ha
    rcases List.mem_cons.mp ha with rfl | tail
    · exact ex
    · exact ih ht es a tail

def FailsAt (m : Nat) : Prop :=
  ∃ c : Counts, total c = 3*m ∧ ∀ a ∈ physicalRows c, a ≤ m

private theorem regular_sum (c : Counts) : (physicalRows c).sum = 8*total c := by
  simp [physicalRows, total, row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]
  <;> omega

private theorem integral_row_identity (c : Counts) :
    16*c.v0 + (5 * row2 c + row3 c + 9 * row6 c + row8 c + 4 * row10 c + row11 c + row12 c + row15 c) = 3 * row0 c + 4 * row1 c + 3 * row4 c + 8 * row5 c + 3 * row7 c + 3 * row9 c + 3 * row13 c := by
  simp [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]
  <;> omega

def witness (k : Nat) : Counts := ⟨k, 0, k, k, k, 0, k, k, k, k, 0, k, k, k, 0, k⟩

theorem slot_obstruction_spectrum (m : Nat) : FailsAt m ↔ 4 ∣ m := by
  constructor
  · rintro ⟨c, hc, h⟩
    have hn : (physicalRows c).length = 24 := rfl
    have hs : (physicalRows c).sum = (physicalRows c).length * m := by
      rw [regular_sum, hn, hc]
      omega
    have ht := all_equal (physicalRows c) m h hs
    have e0 : row0 c = m := ht _ (by simp [physicalRows])
    have e1 : row1 c = m := ht _ (by simp [physicalRows])
    have e2 : row2 c = m := ht _ (by simp [physicalRows])
    have e3 : row3 c = m := ht _ (by simp [physicalRows])
    have e4 : row4 c = m := ht _ (by simp [physicalRows])
    have e5 : row5 c = m := ht _ (by simp [physicalRows])
    have e6 : row6 c = m := ht _ (by simp [physicalRows])
    have e7 : row7 c = m := ht _ (by simp [physicalRows])
    have e8 : row8 c = m := ht _ (by simp [physicalRows])
    have e9 : row9 c = m := ht _ (by simp [physicalRows])
    have e10 : row10 c = m := ht _ (by simp [physicalRows])
    have e11 : row11 c = m := ht _ (by simp [physicalRows])
    have e12 : row12 c = m := ht _ (by simp [physicalRows])
    have e13 : row13 c = m := ht _ (by simp [physicalRows])
    have e15 : row15 c = m := ht _ (by simp [physicalRows])
    have key := integral_row_identity c
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e15] at key
    exact ⟨c.v0, by omega⟩
  · rintro ⟨k, rfl⟩
    refine ⟨witness k, ?_, ?_⟩
    · simp [total, witness]
      <;> omega
    · intro a ha
      simp [physicalRows, witness, row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15] at ha
      omega

theorem third_but_not_fourth :
    (¬ FailsAt 1) ∧ (¬ FailsAt 2) ∧ (¬ FailsAt 3) ∧ FailsAt 4 := by
  simp only [slot_obstruction_spectrum]
  decide

#print axioms row_table_is_disjointness
#print axioms slot_obstruction_spectrum
#print axioms third_but_not_fourth
end ExtremalD3
