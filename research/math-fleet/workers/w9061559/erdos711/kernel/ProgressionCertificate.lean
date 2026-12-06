import HallCertificate

namespace WindowCertificate

/-- Certify a whole row by inspecting only the consecutive multiples whose
values are strictly between m and m+L. The bounds may also enclose a
superset of those multiples. -/
theorem coverProgression (d m L lo count : Nat) (slots : List Nat)
    (before : lo * d ≤ m) (after : m + L ≤ (lo + 1 + count) * d)
    (allow : ∀ t : Fin count, (lo + 1 + t.val) * d - m ∈ slots) :
    ∀ j : Fin L, 0 < j.val → d ∣ m + j.val → j.val ∈ slots := by
  intro j positive hd
  obtain ⟨k, hk⟩ := hd
  rw [Nat.mul_comm d k] at hk
  have low : lo < k := by
    apply Nat.lt_of_not_ge
    intro bad
    have bound := Nat.mul_le_mul_right d bad
    omega
  have high : k < lo + 1 + count := by
    apply Nat.lt_of_not_ge
    intro bad
    have bound := Nat.mul_le_mul_right d bad
    have upper := j.isLt
    omega
  let t : Fin count := ⟨k - (lo + 1), by omega⟩
  have index : lo + 1 + t.val = k := by
    change lo + 1 + (k - (lo + 1)) = k
    omega
  have mem := allow t
  rw [index, ← hk, Nat.add_sub_cancel_left] at mem
  exact mem

end WindowCertificate
