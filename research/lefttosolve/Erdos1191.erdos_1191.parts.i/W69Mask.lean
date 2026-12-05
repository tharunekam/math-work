import W69Compact
import Mathlib.Order.Fin.Basic

/-! # Kernel certification of finite Sidon sets by disjoint positive-difference bitsets -/

namespace W69Mask

/-- Bit `v` records whether `v` occurs among the marks. -/
def mask : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| mask xs

private theorem marked {xs : List ℕ} {v : ℕ} (h : v ∈ xs) :
    (mask xs).testBit v = true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · simp [mask, Nat.shiftLeft_eq, Nat.testBit_two_pow_self]
    · simp [mask, ih ht]

/-- Bits of differences from `a` to larger marks, offset by one. -/
def row (m a : ℕ) := m >>> (a + 1)

/-- Each row must be disjoint from the union of the previously checked rows. -/
def sweep (m : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | seen, a :: xs =>
    decide (seen &&& row m a = 0) && sweep m (seen ||| row m a) xs

private theorem disjoint_bit {a b j : ℕ} (h : a &&& b = 0)
    (hb : b.testBit j = true) : a.testBit j = false := by
  have he := congrArg (fun z : ℕ => z.testBit j) h
  simpa [hb] using he

private theorem fresh {xs : List ℕ} {m seen a d : ℕ} (h : sweep m seen xs = true)
    (ha : a ∈ xs) (bit : (row m a).testBit d = true) :
    seen.testBit d = false := by
  induction xs generalizing seen with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [sweep, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp ha with rfl | ht
    · exact disjoint_bit h.1 bit
    · have hz := ih h.2 ht
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at hz
      exact hz.1

private theorem unique_row {xs : List ℕ} {m seen u v d : ℕ}
    (h : sweep m seen xs = true) (hu : u ∈ xs) (hv : v ∈ xs)
    (bu : (row m u).testBit d = true) (bv : (row m v).testBit d = true) : u = v := by
  induction xs generalizing seen with
  | nil => simp at hu
  | cons x xs ih =>
    simp only [sweep, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hu with rfl | hu
    · rcases List.mem_cons.mp hv with rfl | hv
      · rfl
      · have hf := fresh h.2 hv bv
        simp [bu] at hf
    · rcases List.mem_cons.mp hv with rfl | hv
      · have hf := fresh h.2 hu bu
        simp [bv] at hf
      · exact ih h.2 hu hv

private theorem gap_bit {xs : List ℕ} {a b : ℕ} (hb : b ∈ xs) (hab : a < b) :
    (row (mask xs) a).testBit (b - a - 1) = true := by
  rw [row, Nat.testBit_shiftRight, show a + 1 + (b - a - 1) = b by omega]
  exact marked hb

/-- Bitwise operations on natural numbers are reduced by the Lean kernel. -/
def check (xs : List ℕ) := sweep (mask xs) 0 xs

/-- The bitset test implies the full four-point Sidon property for the input marks. -/
theorem sidon_of_check {xs : List ℕ} (h : check xs = true) :
    IsSidon {n : ℕ | n ∈ xs} := by
  intro x hx y hy s hs t ht hsum
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · have hts : t < s := by omega
    have bg := gap_bit hs hts
    rw [show s - t - 1 = y - x - 1 by omega] at bg
    have e := unique_row h hx ht (gap_bit hy hxy) bg
    exact Or.inr ⟨e, by omega⟩
  · exact Or.inl ⟨hxy, by omega⟩
  · have hst : s < t := by omega
    have bg := gap_bit ht hst
    rw [show t - s - 1 = x - y - 1 by omega] at bg
    have e := unique_row h hy hs (gap_bit hx hyx) bg
    exact Or.inr ⟨by omega, e.symm⟩

/-- A verified tuple supplies the exact finite prefix used in the root equivalence. -/
theorem prefix_of_check (r c : ℕ → ℕ) (H : ℕ)
    (p : Fin (r H + 1) → Fin (c H + 1)) (inc : StrictMono (fun i => (p i).val))
    (caps : ∀ (k : Fin (H + 1)) i, i.val = r k.val → (p i).val ≤ c k.val)
    (checked : check (List.ofFn fun i => (p i).val) = true) :
    W69Compact.Prefix r c H := by
  refine ⟨p, fun _ _ hij => inc hij, ?_, caps⟩
  intro i j s t hsum
  have mem (z) : (p z).val ∈ List.ofFn (fun i => (p i).val) :=
    List.mem_ofFn.mpr ⟨z, rfl⟩
  exact sidon_of_check checked _ (mem i) _ (mem j) _ (mem s) _ (mem t) hsum

end W69Mask
