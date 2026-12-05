import FleetHelpers.TemplateCompression
import FleetHelpers.StrictSixGeometry
import Mathlib.Tactic.Positivity

/-! A sharp six-colour example with a covered, strictly compressible pair
and no tetrahedron-free colour identification. The two boundary faces map
to the classical three-colour cyclic template by different maps. -/
noncomputable section
namespace FleetHelpers.StrictSixTemplate
open FleetHelpers.TemplateCompression

def cyclic (x y z : ℝ) : ℝ := 6*x*y*z + 3*(x^2*y+y^2*z+z^2*x)

private theorem first_chamber (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    9*cyclic (z+y+x) (z+y) z ≤ 5*((z+y+x)+(z+y)+z)^3 := by
  apply sub_nonneg.mp
  unfold cyclic
  ring_nf
  positivity

private theorem second_chamber (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    9*cyclic (z+y) (z+y+x) z ≤ 5*((z+y)+(z+y+x)+z)^3 := by
  apply sub_nonneg.mp
  unfold cyclic
  ring_nf
  positivity

private theorem last_minimum (a b c : ℝ) (hc : 0 ≤ c) (ha : c ≤ a) (hb : c ≤ b) :
    9*cyclic a b c ≤ 5*(a+b+c)^3 := by
  rcases le_total b a with h | h
  · have ht := first_chamber (a-b) (b-c) c (sub_nonneg.mpr h) (sub_nonneg.mpr hb) hc
    rw [show c+(b-c) = b by ring, show b+(a-b) = a by ring] at ht
    exact ht
  · have ht := second_chamber (b-a) (a-c) c (sub_nonneg.mpr h) (sub_nonneg.mpr ha) hc
    rw [show c+(a-c) = a by ring, show a+(b-a) = b by ring] at ht
    exact ht

theorem cyclic_upper (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    9*cyclic a b c ≤ 5*(a+b+c)^3 := by
  rcases le_total a b with hab | hba
  · rcases le_total c a with h | h
    · exact last_minimum a b c hc h (h.trans hab)
    calc
      9*cyclic a b c = 9*cyclic b c a := by unfold cyclic; ring
      _ ≤ 5*(b+c+a)^3 := last_minimum b c a ha hab h
      _ = 5*(a+b+c)^3 := by ring
  · rcases le_total c b with h | h
    · exact last_minimum a b c hc (h.trans hba) h
    calc
      9*cyclic a b c = 9*cyclic c a b := by unfold cyclic; ring
      _ ≤ 5*(c+a+b)^3 := last_minimum c a b hb h hba
      _ = 5*(a+b+c)^3 := by ring

def mass (a b c d e f : ℝ) : ℝ :=
  3*a*a*c +
  3*a*a*d +
  6*a*b*d +
  6*a*c*e +
  6*a*c*f +
  6*a*d*e +
  6*a*d*f +
  3*b*b*d +
  3*b*b*f +
  3*b*c*c +
  6*b*c*d +
  6*b*c*e +
  6*b*c*f +
  6*b*d*e +
  3*b*e*e +
  6*b*e*f +
  3*c*f*f +
  6*d*e*f

theorem exact_chord (a b c d e f : ℝ) :
    a*mass (a+b) 0 c d e f+b*mass 0 (a+b) c d e f-(a+b)*mass a b c d e f =
      3*a*b*(a+b)*(c+f) := by
  unfold mass
  ring

theorem boundary (a b c d e f : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hf : 0 ≤ f) :
    mass a b c d e f ≤ mass (a+b) 0 c d e f ∨
    mass a b c d e f ≤ mass 0 (a+b) c d e f := by
  rcases ha.eq_or_lt with h | hap
  · subst a
    exact Or.inr (by simp)
  rcases hb.eq_or_lt with h | hbp
  · subst b
    exact Or.inl (by simp)
  apply endpoint_of_chord hap hbp
  apply sub_nonneg.mp
  rw [exact_chord]
  positivity

theorem sharp_upper (a b c d e f : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    mass a b c d e f ≤ (5/9)*(a+b+c+d+e+f)^3 := by
  have left : mass (a+b) 0 c d e f ≤ cyclic (a+b+e+f) (c+d) 0 := by
    apply sub_nonneg.mp
    unfold mass cyclic
    ring_nf
    positivity
  have right : mass 0 (a+b) c d e f ≤ cyclic (a+b) (d+f) (c+e) := by
    apply sub_nonneg.mp
    unfold mass cyclic
    ring_nf
    positivity
  rcases boundary a b c d e f ha hb hc hf with bl | br
  · have upper := cyclic_upper (a+b+e+f) (c+d) 0 (by positivity) (by positivity) le_rfl
    rw [show (a+b+e+f)+(c+d)+0 = a+b+c+d+e+f by ring] at upper
    linarith only [bl, left, upper]
  · have upper := cyclic_upper (a+b) (d+f) (c+e) (by positivity) (by positivity) (by positivity)
    rw [show (a+b)+(d+f)+(c+e) = a+b+c+d+e+f by ring] at upper
    linarith only [br, right, upper]

theorem sharp_attained : mass 0 (1/3) (1/3) 0 0 (1/3) = 5/9 := by
  norm_num [mass]


/-- Actual ordered weight of the finite unordered word table in the geometric certificate. -/
def listedMass (w : ℕ → ℝ) : ℝ :=
  (StrictSixGeometry.words.map fun ⟨i,j,k⟩ =>
    (if i = j ∨ j = k then (3 : ℝ) else 6)*w i*w j*w k).sum

theorem listed_mass (w : ℕ → ℝ) :
    listedMass w = mass (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) := by
  simp [listedMass, StrictSixGeometry.words, mass]
  ring

theorem listed_upper (w : ℕ → ℝ) (hn : ∀ i, 0 ≤ w i) :
    listedMass w ≤ (5/9)*(w 0+w 1+w 2+w 3+w 4+w 5)^3 := by
  rw [listed_mass]
  exact sharp_upper _ _ _ _ _ _ (hn 0) (hn 1) (hn 2) (hn 3) (hn 4) (hn 5)

end FleetHelpers.StrictSixTemplate
