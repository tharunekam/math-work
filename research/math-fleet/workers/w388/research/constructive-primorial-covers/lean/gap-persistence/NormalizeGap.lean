prelude
import GapPersistence

namespace W388GapPersistence

/-- A translate of a coprime gap of length at least three always has a
    representative entirely inside the ordinary period. Both neighbors of a
    multiple of the modulus are units, so the only gap crossing a period
    boundary can have length two. -/
theorem normalize_long_gap {m anchor width : Nat} (modulus : 2 ≤ m)
    (length : 3 ≤ width) (left : m.Coprime anchor) (right : m.Coprime (anchor+width))
    (empty : ∀ i, 1 ≤ i → i < width → ¬m.Coprime (anchor+i)) :
    IsGap m (anchor % m) (anchor % m + width) := by
  let r := anchor % m
  have rm : r < m := Nat.mod_lt _ (by omega)
  have offset (i : Nat) : m.Coprime (r+i) ↔ m.Coprime (anchor+i) := by
    have decomp := Nat.mod_add_div anchor m
    rw [Nat.mul_comm m (anchor / m)] at decomp
    have eq : anchor+i = (r+i)+(anchor/m)*m := by dsimp [r]; omega
    rw [eq]
    simp only [Nat.Coprime, Nat.gcd_add_mul_right_right]
  have no : ∀ s, r < s → s < r+width → ¬m.Coprime s := by
    intro s lo hi hs
    have eq : r+(s-r)=s := by omega
    apply empty (s-r) (by omega) (by omega)
    exact (offset (s-r)).mp (eq.symm ▸ hs)
  have pre : m.Coprime (m-1) := by
    simp only [Nat.Coprime, Nat.gcd_self_sub_right (show 1 ≤ m by omega), Nat.gcd_one_right]
  have post : m.Coprime (m+1) := by
    rw [Nat.add_comm m 1]
    simp only [Nat.Coprime, Nat.gcd_add_self_right, Nat.gcd_one_right]
  have bound : r+width < m := by
    rcases Nat.lt_or_ge (r+width) m with good | crossing
    · exact good
    · rcases Nat.lt_or_ge r (m-1) with before | adjacent
      · exact (no (m-1) before (by omega) pre).elim
      · exact (no (m+1) (by omega) (by omega) post).elim
  refine ⟨by dsimp [r] at *; omega, bound, ?_, (offset width).mpr right, no⟩
  simpa only [Nat.add_zero] using (offset 0).mpr (by simpa only [Nat.add_zero] using left)

#print axioms normalize_long_gap

end W388GapPersistence
