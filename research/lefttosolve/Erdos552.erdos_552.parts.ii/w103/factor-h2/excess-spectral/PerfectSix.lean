import Std

/-! A parity certificate for the forced signed quotient when k=6. -/
namespace Ramsey552.PerfectSix

/-- No integer edge labels can give odd sums on all nine four-cycles.
Each term s i j indexes an unoriented edge with i<j. -/
theorem nine (s : Nat→Nat→Int)
    (h0 : ∃ z : Int, s 0 1+s 1 7+s 2 7+s 0 2=2*z+1)
    (h1 : ∃ z : Int, s 0 1+s 1 13+s 4 13+s 0 4=2*z+1)
    (h2 : ∃ z : Int, s 0 2+s 2 14+s 5 14+s 0 5=2*z+1)
    (h3 : ∃ z : Int, s 0 4+s 4 10+s 5 10+s 0 5=2*z+1)
    (h4 : ∃ z : Int, s 1 2+s 2 7+s 7 13+s 1 13=2*z+1)
    (h5 : ∃ z : Int, s 1 2+s 2 14+s 7 14+s 1 7=2*z+1)
    (h6 : ∃ z : Int, s 4 5+s 5 10+s 10 13+s 4 13=2*z+1)
    (h7 : ∃ z : Int, s 4 5+s 5 14+s 10 14+s 4 10=2*z+1)
    (h8 : ∃ z : Int, s 7 13+s 10 13+s 10 14+s 7 14=2*z+1) : False := by
  obtain ⟨z0,h0⟩ := h0
  obtain ⟨z1,h1⟩ := h1
  obtain ⟨z2,h2⟩ := h2
  obtain ⟨z3,h3⟩ := h3
  obtain ⟨z4,h4⟩ := h4
  obtain ⟨z5,h5⟩ := h5
  obtain ⟨z6,h6⟩ := h6
  obtain ⟨z7,h7⟩ := h7
  obtain ⟨z8,h8⟩ := h8
  have contradiction : 2*(s 0 1+s 1 7+s 2 7+s 0 2+s 1 13+s 4 13+s 0 4+s 2 14+s 5 14+s 0 5+s 4 10+s 5 10+s 1 2+s 7 13+s 7 14+s 4 5+s 10 13+s 10 14)-2*(z0+z1+z2+z3+z4+z5+z6+z7+z8)=9 := by
    calc
      _ = (s 0 1+s 1 7+s 2 7+s 0 2-2*z0)+(s 0 1+s 1 13+s 4 13+s 0 4-2*z1)+(s 0 2+s 2 14+s 5 14+s 0 5-2*z2)+(s 0 4+s 4 10+s 5 10+s 0 5-2*z3)+(s 1 2+s 2 7+s 7 13+s 1 13-2*z4)+(s 1 2+s 2 14+s 7 14+s 1 7-2*z5)+(s 4 5+s 5 10+s 10 13+s 4 13-2*z6)+(s 4 5+s 5 14+s 10 14+s 4 10-2*z7)+(s 7 13+s 10 13+s 10 14+s 7 14-2*z8) := by grind +ring
      _ = 9 := by rw [h0]; rw [h1]; rw [h2]; rw [h3]; rw [h4]; rw [h5]; rw [h6]; rw [h7]; rw [h8]; omega
  omega

#print axioms nine
end Ramsey552.PerfectSix
