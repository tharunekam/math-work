import FleetHelpers.StrictSixTemplate
import Mathlib.Tactic.LinearCombination

/-! Stability and the unique maximizing probability vector of the nonquotient
six-colour template. -/
noncomputable section
namespace FleetHelpers.StrictSixTemplate

def energy (a b c : ℝ) : ℝ :=
  9*cyclic a b c + (a+b+c)*((a-b)^2+(b-c)^2+(c-a)^2)/2

private theorem first_gap (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    energy (z+y+x) (z+y) z ≤ 5*((z+y+x)+(z+y)+z)^3 := by
  apply sub_nonneg.mp
  unfold energy cyclic
  ring_nf
  positivity

private theorem second_gap (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    energy (z+y) (z+y+x) z ≤ 5*((z+y)+(z+y+x)+z)^3 := by
  apply sub_nonneg.mp
  unfold energy cyclic
  ring_nf
  positivity

private theorem last_gap (a b c : ℝ) (hc : 0 ≤ c) (ha : c ≤ a) (hb : c ≤ b) :
    energy a b c ≤ 5*(a+b+c)^3 := by
  rcases le_total b a with h | h
  · have ht := first_gap (a-b) (b-c) c (sub_nonneg.mpr h) (sub_nonneg.mpr hb) hc
    rw [show c+(b-c) = b by ring, show b+(a-b) = a by ring] at ht
    exact ht
  · have ht := second_gap (b-a) (a-c) c (sub_nonneg.mpr h) (sub_nonneg.mpr ha) hc
    rw [show c+(a-c) = a by ring, show a+(b-a) = b by ring] at ht
    exact ht

theorem cyclic_gap (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    energy a b c ≤ 5*(a+b+c)^3 := by
  rcases le_total a b with hab | hba
  · rcases le_total c a with h | h
    · exact last_gap a b c hc h (h.trans hab)
    calc
      energy a b c = energy b c a := by unfold energy cyclic; ring
      _ ≤ 5*(b+c+a)^3 := last_gap b c a ha hab h
      _ = 5*(a+b+c)^3 := by ring
  · rcases le_total c b with h | h
    · exact last_gap a b c hc (h.trans hba) h
    calc
      energy a b c = energy c a b := by unfold energy cyclic; ring
      _ ≤ 5*(c+a+b)^3 := last_gap c a b hb h hba
      _ = 5*(a+b+c)^3 := by ring

theorem two_colour (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    9*cyclic x y 0 ≤ 4*(x+y)^3 := by
  apply sub_nonneg.mp
  rw [show 4*(x+y)^3-9*cyclic x y 0=(x-2*y)^2*(4*x+y) by unfold cyclic; ring]
  positivity

theorem right_loss (b c d e f : ℝ) :
    cyclic b (d+f) (c+e)-mass 0 b c d e f =
      3*d^2*(c+e)+6*c*d*f+3*e*f^2 := by
  unfold cyclic mass
  ring

/-- A positive first colour forces a quantitative loss independently of the
other colour weights. The final term is the additional strict curvature. -/
theorem gap (a b c d e f : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    9*(a+b)*mass a b c d e f + a*(a+b+c+d+e+f)^3 + 27*a*b*(a+b)*(c+f) ≤
      5*(a+b)*(a+b+c+d+e+f)^3 := by
  let S := a+b+c+d+e+f
  let L := mass (a+b) 0 c d e f
  let R := mass 0 (a+b) c d e f
  have left : L ≤ cyclic (a+b+e+f) (c+d) 0 := by
    apply sub_nonneg.mp
    unfold L mass cyclic
    ring_nf
    positivity
  have ul := two_colour (a+b+e+f) (c+d) (by positivity) (by positivity)
  rw [show (a+b+e+f)+(c+d) = S by dsimp [S]; ring] at ul
  have l : 9*L ≤ 4*S^3 := by linarith only [ul,left]
  have ur := sharp_upper 0 (a+b) c d e f le_rfl (add_nonneg ha hb) hc hd he hf
  change R ≤ (5/9)*(0+(a+b)+c+d+e+f)^3 at ur
  rw [zero_add] at ur
  have r : 9*R ≤ 5*S^3 := by dsimp only [S]; linarith only [ur]
  change 9*(a+b)*mass a b c d e f+a*S^3+27*a*b*(a+b)*(c+f) ≤ 5*(a+b)*S^3
  calc
    _ = a*(9*L)+b*(9*R)+a*S^3 := by
      dsimp only [L,R]
      linear_combination -9*exact_chord a b c d e f
    _ ≤ a*(4*S^3)+b*(5*S^3)+a*S^3 :=
      add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left l ha)
        (mul_le_mul_of_nonneg_left r hb)) _
    _ = _ := by ring

theorem unique_maximizer (a b c d e f : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hs : a+b+c+d+e+f=1)
    (hP : mass a b c d e f=5/9) :
    a=0 ∧ b=1/3 ∧ c=1/3 ∧ d=0 ∧ e=0 ∧ f=1/3 := by
  have gl := gap a b c d e f ha hb hc hd he hf
  rw [hs,hP] at gl
  have nc : 0 ≤ 27*a*b*(a+b)*(c+f) := by positivity
  have a0 : a=0 := by nlinarith only [gl,nc,ha]
  subst a
  simp only [zero_add] at hs
  have sum : b+(d+f)+(c+e)=1 := by linarith only [hs]
  have nr : 0 ≤ cyclic b (d+f) (c+e)-mass 0 b c d e f := by
    rw [right_loss]
    positivity
  have upper := cyclic_gap b (d+f) (c+e) hb (add_nonneg hd hf) (add_nonneg hc he)
  unfold energy at upper
  rw [sum] at upper
  have p := sq_nonneg (b-(d+f))
  have q := sq_nonneg ((d+f)-(c+e))
  have t := sq_nonneg ((c+e)-b)
  have pz : (b-(d+f))^2=0 := by linarith only [upper,nr,hP,p,q,t]
  have qz : ((d+f)-(c+e))^2=0 := by linarith only [upper,nr,hP,p,q,t]
  have x : b=d+f := sub_eq_zero.mp (sq_eq_zero_iff.mp pz)
  have y : d+f=c+e := sub_eq_zero.mp (sq_eq_zero_iff.mp qz)
  have b3 : b=1/3 := by linarith only [sum,x,y]
  have v3 : d+f=1/3 := by linarith only [b3,x]
  have w3 : c+e=1/3 := by linarith only [v3,y]
  have cyc : cyclic b (d+f) (c+e) = 5/9 := by rw [b3,v3,w3]; norm_num [cyclic]
  have loss := right_loss b c d e f
  rw [cyc,hP,w3] at loss
  have pos₁ : 0 ≤ 6*c*d*f := by positivity
  have pos₂ : 0 ≤ 3*e*f^2 := by positivity
  have dz : d^2=0 := by linarith only [loss,pos₁,pos₂,sq_nonneg d]
  have d0 : d=0 := sq_eq_zero_iff.mp dz
  have f3 : f=1/3 := by linarith only [v3,d0]
  rw [d0,f3] at loss
  have e0 : e=0 := by linarith only [loss]
  exact ⟨rfl,b3,by linarith only [w3,e0],d0,e0,f3⟩

end FleetHelpers.StrictSixTemplate
