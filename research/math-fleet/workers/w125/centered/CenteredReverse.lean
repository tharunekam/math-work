import Init

namespace A087597.CenteredReverse

/-- The digit distance used by the decimal difference map. -/
def digitDistance (a b : Int) : Int := if a ≤ b then b - a else a - b

theorem distance_parity (a b : Int) : ∃ e : Int, digitDistance a b = a + b + 2 * e := by
  unfold digitDistance
  split
  · exact ⟨-a, by omega⟩
  · exact ⟨-b, by omega⟩

/-- The physical previous carry `5*h - P*b` follows from the last digit b
and the fact that Q is a multiple of 5. Normalizing one transition gives the
code of the previous digit modulo 50. -/
theorem transition_code (p0 t z h a b : Int) :
    ∃ w : Int,
      10 * (5*h - (p0 + 5*t)*b) + (25 + 50*z)*digitDistance a b =
        25*a + 5*(5 - 2*p0)*b + 50*w := by
  obtain ⟨e, he⟩ := distance_parity a b
  refine ⟨h - t*b + e + z*digitDistance a b, ?_⟩
  rw [he]
  grind

/-- Reduced square numerators prime to 5 have residue 1 or 4. The two
corresponding digit codes are injective. -/
theorem digit_of_code {p0 a b c h k : Int} (hp : p0 = 1 ∨ p0 = 4)
    (hb : 0 ≤ b ∧ b ≤ 9) (hc : 0 ≤ c ∧ c ≤ 9)
    (eqn : 25*a + 5*(5 - 2*p0)*b + 50*h =
      25*a + 5*(5 - 2*p0)*c + 50*k) : b = c := by
  rcases hp with rfl | rfl <;> omega

/-- Equal current carries and last digits determine the previous digit for
all physical incoming transitions at a denominator divisible by five. -/
theorem previous_digit_unique {p0 t z h k a b c : Int}
    (hp : p0 = 1 ∨ p0 = 4)
    (hb : 0 ≤ b ∧ b ≤ 9) (hc : 0 ≤ c ∧ c ≤ 9)
    (same : 10*(5*h - (p0+5*t)*b) + (25+50*z)*digitDistance a b =
            10*(5*k - (p0+5*t)*c) + (25+50*z)*digitDistance a c) : b = c := by
  obtain ⟨r, hr⟩ := transition_code p0 t z h a b
  obtain ⟨s, hs⟩ := transition_code p0 t z k a c
  exact digit_of_code hp hb hc (hr.symm.trans (same.trans hs))

theorem square_residue_five (u : Int) (hu : u % 5 ≠ 0) :
    (u*u) % 5 = 1 ∨ (u*u) % 5 = 4 := by
  have h : u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
  rw [Int.mul_emod]
  rcases h with h | h | h | h <;> rw [h] <;> decide

/-- In current and previous prefixes, `x` and `y` are the portions preceding
   their previous last digits. The values `f` and `g` can be their actual
   digit transforms, but the conclusion does not even require this. -/
theorem physical_previous_digit_unique (u k x y f g a b c : Int)
    (hu : u % 5 ≠ 0) (hb : 0 ≤ b ∧ b ≤ 9) (hc : 0 ≤ c ∧ c ≤ 9)
    (same :
      10*((5+10*k)^2*f - (u*u)*(10*x+b)) + (5+10*k)^2*digitDistance a b =
      10*((5+10*k)^2*g - (u*u)*(10*y+c)) + (5+10*k)^2*digitDistance a c) : b = c := by
  let p0 := (u*u)%5
  let t := (u*u)/5
  let z := 2*k + 2*k*k
  have hP : p0+5*t = u*u := by dsimp [p0, t]; omega
  have hQ : 25+50*z = (5+10*k)^2 := by dsimp [z]; grind
  let h := (5+20*k+20*k*k)*f - 2*(u*u)*x
  let h' := (5+20*k+20*k*k)*g - 2*(u*u)*y
  apply previous_digit_unique (p0 := p0) (t := t) (z := z) (h := h) (k := h') (a := a)
          (square_residue_five u hu) hb hc
  rw [hP, hQ]
  have h1 : 5*h - (u*u)*b = (5+10*k)^2*f - (u*u)*(10*x+b) := by dsimp [h]; grind
  have h2 : 5*h' - (u*u)*c = (5+10*k)^2*g - (u*u)*(10*y+c) := by dsimp [h']; grind
  simpa only [h1, h2] using same

end A087597.CenteredReverse

#print axioms A087597.CenteredReverse.physical_previous_digit_unique
