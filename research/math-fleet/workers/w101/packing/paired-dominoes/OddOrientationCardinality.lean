import Mathlib

namespace W101.PairedStripes

/-- An index j represents the odd domino scale 2j+1. -/
def oddWeight (xs : List ℕ) : ℕ :=
  (xs.map (fun x => 2*x+1)).sum

theorem oddWeight_formula (xs : List ℕ) :
    oddWeight xs = 2*xs.sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (2*x+1) + oddWeight xs = 2*(x+xs.sum) + (xs.length+1)
    omega

/-- A nonempty balanced stripe class needs at least four different odd scales. -/
theorem stripe_class_card (pos neg : List ℕ)
    (disjoint : ∀ k ∈ pos, k ∉ neg) (balanced : oddWeight pos = oddWeight neg) :
    pos.length + neg.length = 0 ∨ 4 ≤ pos.length + neg.length := by
  cases pos with
  | nil =>
    cases neg with
    | nil => simp
    | cons q qs =>
      change 0 = (2*q+1) + oddWeight qs at balanced
      omega
  | cons p ps =>
    cases neg with
    | nil =>
      change (2*p+1) + oddWeight ps = 0 at balanced
      omega
    | cons q qs =>
      by_cases enough : 4 ≤ (p::ps).length + (q::qs).length
      · exact Or.inr enough
      · have arithmetic := balanced
        rw [oddWeight_formula, oddWeight_formula] at arithmetic
        simp only [List.length_cons] at enough arithmetic
        have lens : ps.length = 0 ∧ qs.length = 0 := by omega
        cases ps with
        | cons a tail => simp at lens
        | nil =>
          cases qs with
          | cons a tail => simp at lens
          | nil =>
            change (2*p+1) + 0 = (2*q+1) + 0 at balanced
            have same : p=q := by omega
            subst q
            exact False.elim (disjoint p (by simp) (by simp))

/-- The four orientation-class sizes for two 70-squares. Each square has
2 mod 4 odd-scale dominoes by area mod 8. The full inventory has twelve. -/
theorem forced_alignment (x y z t : ℕ)
    (total : x+y+z+t = 12) (modA : ∃ a, x+y=4*a+2) (modB : ∃ b, z+t=4*b+2)
    (hx : x=0 ∨ 4≤x) (hy : y=0 ∨ 4≤y) (hz : z=0 ∨ 4≤z) (ht : t=0 ∨ 4≤t) :
    (x+y=6 ∧ z+t=6) ∧ (x=0 ∨ y=0) ∧ (z=0 ∨ t=0) := by
  obtain ⟨a, ha⟩ := modA
  obtain ⟨b, hb⟩ := modB
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    rcases hz with hz|hz <;> rcases ht with ht|ht <;> omega

#print axioms stripe_class_card
#print axioms forced_alignment

end W101.PairedStripes
