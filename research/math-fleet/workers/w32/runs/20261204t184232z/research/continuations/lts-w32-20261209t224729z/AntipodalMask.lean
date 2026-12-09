import Mathlib.Tactic

namespace Fleet661

/-- The actual squared cross label of a point and the negative of another. -/
def antipodalMaskLabel (a b : ℤ × ℤ) : ℤ :=
  (a.1+b.1)^2 + (a.2+b.2)^2

theorem antipodalMaskLabel_comm (a b : ℤ × ℤ) :
    antipodalMaskLabel a b = antipodalMaskLabel b a := by
  unfold antipodalMaskLabel
  ring

/-- A common Gaussian factor gives the exact norm factor, not just a residue envelope. -/
theorem antipodalMask_common_factor (x y u v s t : ℤ) :
    antipodalMaskLabel (x*u-y*v,x*v+y*u) (x*s-y*t,x*t+y*s) =
      (x^2+y^2)*antipodalMaskLabel (u,v) (s,t) := by
  simp only [antipodalMaskLabel]
  ring

/-- Two clean row/column fingerprints allow only the two matchings of their projections. -/
theorem antipodalMask_clean_rectangle (a b c d e f g h : ℕ)
    (hr : (e=a ∧ g=b) ∨ (e=b ∧ g=a))
    (hc : (f=c ∧ h=d) ∨ (f=d ∧ h=c)) :
    ((e,f)=(a,c) ∧ (g,h)=(b,d)) ∨
    ((e,f)=(a,d) ∧ (g,h)=(b,c)) ∨
    ((e,f)=(b,c) ∧ (g,h)=(a,d)) ∨
    ((e,f)=(b,d) ∧ (g,h)=(a,c)) := by
  rcases hr with ⟨r,s⟩ | ⟨r,s⟩ <;>
    rcases hc with ⟨t,u⟩ | ⟨t,u⟩ <;>
    simp [r,s,t,u]

end Fleet661
