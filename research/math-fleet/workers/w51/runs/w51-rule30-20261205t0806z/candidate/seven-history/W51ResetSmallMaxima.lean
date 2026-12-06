import W51ResetExtremalCost

/-! Exact small-block maxima for a permanently black wall. The first
four use the general nine-tick bound; the next four additionally use
the eighteen-cell potential inequality. -/
namespace W51.ResetSmallMaxima
open W51.SevenHistory W51.BlackPairDelay W51.MovingPair W51.MovingPairGrowth
open W51.ResetPathExact W51.ResetExtremalCost

theorem four : maximum 4=36 := by
  have concrete : elapsed 158661 4=36 := by decide +kernel
  have lo := upper 158661 4
  have hi := envelope 4
  omega

theorem short_upper (law : W51.MovingPair.FiniteLaw) (n : Nat) :
    maximum n≤(26*n+4)/3 := by
  obtain ⟨s,evol,wall,attains⟩ := physical_maximum n
  have lim := W51.MovingPairGrowth.deadline law s evol 0 0 (fun t _ => wall t) n
  rw [attains,Nat.zero_add] at lim
  exact lim

theorem five_through_eight (law : W51.MovingPair.FiniteLaw) :
    maximum 5=44 ∧ maximum 6=53 ∧ maximum 7=62 ∧ maximum 8=70 := by
  have trace5 : elapsed 73307731 5=44 := by decide +kernel
  have lo5 := upper 73307731 5
  have hi5 := short_upper law 5
  have trace6 : elapsed 47062259 6=53 := by decide +kernel
  have lo6 := upper 47062259 6
  have hi6 := short_upper law 6
  have trace7 : elapsed 1152580127685 7=62 := by decide +kernel
  have lo7 := upper 1152580127685 7
  have hi7 := short_upper law 7
  have trace8 : elapsed 6630116486597 8=70 := by decide +kernel
  have lo8 := upper 6630116486597 8
  have hi8 := short_upper law 8
  omega

#print axioms four
#print axioms short_upper
#print axioms five_through_eight
end W51.ResetSmallMaxima
