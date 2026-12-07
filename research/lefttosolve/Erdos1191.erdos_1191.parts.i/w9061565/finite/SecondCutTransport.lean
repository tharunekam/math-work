import Mathlib

namespace SecondCutTransport

/-- Number of copies of one summand translated by a cut. -/
def hit (q k : ℕ) : ℤ := if q ≤ k then 1 else 0

def translate (x : ℕ → ℤ) (q : ℕ) (s : ℤ) (k : ℕ) : ℤ :=
  if q ≤ k then x k - s else x k

theorem pair_sum (x : ℕ → ℤ) (q i j : ℕ) (s : ℤ) :
    translate x q s i + translate x q s j =
      x i + x j - (hit q i + hit q j) * s := by
  unfold translate hit
  split_ifs <;> ring

/-- A previous equality survives a second shift of any integer magnitude if
both unordered pairs contain the same number of suffix indices. -/
theorem collision_survives (x : ℕ → ℤ) (q a b c d : ℕ)
    (he : x a + x b = x c + x d)
    (hc : hit q a + hit q b = hit q c + hit q d) (s : ℤ) :
    translate x q s a + translate x q s b =
      translate x q s c + translate x q s d := by
  rw [pair_sum, pair_sum, he, hc]

/-- For a nonzero shift the same count condition is also necessary. -/
theorem collision_survives_iff (x : ℕ → ℤ) (q a b c d : ℕ)
    (he : x a + x b = x c + x d) (s : ℤ) (hs : s ≠ 0) :
    translate x q s a + translate x q s b =
        translate x q s c + translate x q s d ↔
      hit q a + hit q b = hit q c + hit q d := by
  constructor
  · intro ht
    rw [pair_sum, pair_sum, he] at ht
    have h : (hit q a + hit q b)*s - (hit q c + hit q d)*s = 0 := by omega
    rw [← sub_mul] at h
    rcases mul_eq_zero.mp h with hz | hz
    · omega
    · exact (hs hz).elim
  · intro h
    exact collision_survives x q a b c d he h s

/-- Difference-pair crossing and unordered sum multiplicity express the same test. -/
theorem equal_hits_iff_same_crossing (q i j u v : ℕ) (hij : i < j) (huv : u < v) :
    hit q j + hit q u = hit q v + hit q i ↔ ((i < q ∧ q ≤ j) ↔ (u < q ∧ q ≤ v)) := by
  unfold hit
  split_ifs <;> omega

/-- If the revised ruler is injective, different unordered index pairs remain
different unordered pairs of values. -/
theorem different_summands {α β : Type*} (y : α → β) (hy : Function.Injective y)
    {a b c d : α} (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    ¬ ((y a = y c ∧ y b = y d) ∨ (y a = y d ∧ y b = y c)) := by
  rintro (h | h)
  · exact hne (Or.inl ⟨hy h.1, hy h.2⟩)
  · exact hne (Or.inr ⟨hy h.1, hy h.2⟩)

end SecondCutTransport
