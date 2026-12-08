import Init

namespace PentominoSigned

def admissible (h b o : Nat) : Prop := o ≤ h ∧ (2 * o + b) % 3 = h % 3

theorem odd_lines {h b o : Nat} {k : Int} (bound : o ≤ h)
    (balance : (h : Int) - 2 * (o : Int) = 3 * k + (b : Int)) : admissible h b o := by
  exact ⟨bound, by omega⟩

theorem ten_table (b o : Nat) (hb : b ≤ 2) (ok : admissible 10 b o) :
    (b = 0 ∧ (o = 2 ∨ o = 5 ∨ o = 8)) ∨
    (b = 1 ∧ (o = 0 ∨ o = 3 ∨ o = 6 ∨ o = 9)) ∨
    (b = 2 ∧ (o = 1 ∨ o = 4 ∨ o = 7 ∨ o = 10)) := by
  obtain ⟨size, residue⟩ := ok
  omega

theorem eleven_table (b o : Nat) (hb : b ≤ 2) (ok : admissible 11 b o) :
    (b = 0 ∧ (o = 1 ∨ o = 4 ∨ o = 7 ∨ o = 10)) ∨
    (b = 1 ∧ (o = 2 ∨ o = 5 ∨ o = 8 ∨ o = 11)) ∨
    (b = 2 ∧ (o = 0 ∨ o = 3 ∨ o = 6 ∨ o = 9)) := by
  obtain ⟨size, residue⟩ := ok
  omega

#print axioms odd_lines
#print axioms ten_table
#print axioms eleven_table
end PentominoSigned
