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

end SidonGluing
