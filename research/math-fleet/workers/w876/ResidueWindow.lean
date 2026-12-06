import Init

/-!
# A residue interval separates mixed and new pair sums

All new marks have residues in [lo,hi]. When that interval is centered
near q/2 with length less than q/3, the three displayed endpoint bounds
ensure an old plus a new mark cannot equal two new marks.
-/

namespace SidonGluing

theorem residue_window_excludes (q X lo hi : Nat)
    (small : X + hi < q) (lower : X + hi < lo + lo) (upper : hi + hi < q + lo)
    {a b u v : Nat} (ha : a ≤ X)
    (hb : lo ≤ b % q ∧ b % q ≤ hi) (hu : lo ≤ u % q ∧ u % q ≤ hi)
    (hv : lo ≤ v % q ∧ v % q ≤ hi) : a + b ≠ u + v := by
  intro h
  have ha' : a < q := by omega
  have em : (a + b % q) % q = (u % q + v % q) % q := calc
    _ = (a + b) % q := by rw [Nat.add_mod a b q, Nat.mod_eq_of_lt ha']
    _ = (u + v) % q := congrArg (fun n => n % q) h
    _ = _ := Nat.add_mod u v q
  rw [Nat.mod_eq_of_lt (by omega : a + b % q < q)] at em
  by_cases hsum : u % q + v % q < q
  · rw [Nat.mod_eq_of_lt hsum] at em
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ u % q + v % q),
        Nat.mod_eq_of_lt (by omega : u % q + v % q - q < q)] at em
    omega

/-- Ordinary coordinates after shifting a cyclic group of order v to start at t. -/
def afterCut (v t y : Nat) : Nat := if t ≤ y then y - t else y + v - t

theorem residue_after_cut {q v t y : Nat} (ht : t ≤ v) (hv : v % q = 1 % q) :
    (afterCut v t y + t) % q = y % q ∨
      (afterCut v t y + t) % q = (y + 1) % q := by
  by_cases hty : t ≤ y
  · left
    simp only [afterCut, if_pos hty]
    rw [Nat.sub_add_cancel hty]
  · right
    simp only [afterCut, if_neg hty]
    rw [Nat.sub_add_cancel (by omega : t ≤ y + v)]
    rw [Nat.add_mod y v q, Nat.add_mod y 1 q, hv]

/-- Shifting the cut of v representatives enlarges their common arc modulo q
by at most one site, after compensating for the translation by t. -/
theorem arc_after_cut {q v t y start width : Nat} (ht : t ≤ v) (hv : v % q = 1 % q)
    (hy : ∃ k < width, y % q = (start + k) % q) :
    ∃ k < width + 1, (afterCut v t y + t) % q = (start + k) % q := by
  obtain ⟨k, hk, hy⟩ := hy
  rcases residue_after_cut (y := y) ht hv with h | h
  · exact ⟨k, by omega, h.trans hy⟩
  · refine ⟨k + 1, by omega, h.trans ?_⟩
    rw [← Nat.add_assoc, Nat.add_mod y 1 q, Nat.add_mod (start + k) 1 q, hy]

end SidonGluing
