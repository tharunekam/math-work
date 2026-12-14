import Mathlib

namespace W32TriadStrip

def norm (x y : ℤ) : ℤ := x^2 - x*y + y^2
def l0 (a b c d : ℤ) : ℤ := norm (a-c) (b-d)
def l1 (a b c d : ℤ) : ℤ := norm (a+d) (b-c+d)
def l2 (a b c d : ℤ) : ℤ := norm (a+c-d) (b+c)

theorem triad_sum (a b c d : ℤ) :
    l0 a b c d + l1 a b c d + l2 a b c d =
      3*(norm a b + norm c d) := by
  unfold l0 l1 l2 norm
  ring

theorem triad_variance (a b c d : ℤ) :
    3*(l0 a b c d ^ 2 + l1 a b c d ^ 2 + l2 a b c d ^ 2) -
      (l0 a b c d + l1 a b c d + l2 a b c d)^2 =
      18*norm a b*norm c d := by
  unfold l0 l1 l2 norm
  ring

theorem triad_cubic_product (a b c d : ℤ) :
    l0 a b c d * l1 a b c d * l2 a b c d =
      norm (a^3-3*a*b^2+b^3-(c^3-3*c*d^2+d^3))
        (3*a^2*b-3*a*b^2-(3*c^2*d-3*c*d^2)) := by
  unfold l0 l1 l2 norm
  ring

theorem triad_diff1 (a b c d : ℤ) :
    l1 a b c d - l0 a b c d = 3*(a*(c-d)+b*d-(b*c-a*d)) := by
  unfold l0 l1 norm
  ring

theorem triad_diff2 (a b c d : ℤ) :
    l2 a b c d - l0 a b c d = 3*(a*(c-d)+b*d) := by
  unfold l0 l2 norm
  ring

theorem triad_common_mod3 (a b c d : ℤ) :
    (3 : ℤ) ∣ (l1 a b c d - l0 a b c d) ∧
    (3 : ℤ) ∣ (l2 a b c d - l0 a b c d) := by
  constructor
  · exact ⟨a*(c-d)+b*d-(b*c-a*d), triad_diff1 a b c d⟩
  · exact ⟨a*(c-d)+b*d, triad_diff2 a b c d⟩

def A : Finset (ℤ × ℤ) :=
  {(-10,-5),(5,-5),(5,10),(-6,-11),(11,5),(-5,6)}
def B : Finset (ℤ × ℤ) :=
  {(-8,-2),(2,-6),(6,8),(-5,-2),(2,-3),(3,5)}
def labels : Finset ℤ :=
  (A.product B).image (fun z => norm (z.1.1-z.2.1) (z.1.2-z.2.2))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem witness_palette :
    A.card = 6 ∧ B.card = 6 ∧ Disjoint A B ∧
    labels = {7,19,49,64,73,103,124,139,157,193,217,277} := by decide

end W32TriadStrip
