import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

namespace Erdos132.RationalNormFrame

/-- A rational square root of an integer is integral, with its original sign. -/
theorem integer_of_square {x : ℚ} {z : ℤ} (h : x^2=(z:ℚ)) : ∃ k : ℤ, (k:ℚ)=x := by
  obtain ⟨k,hk⟩ := Rat.isSquare_intCast_iff.mp (show IsSquare (z:ℚ) from
    ⟨x,by rw [←h,pow_two]⟩)
  have hsq : x^2=(k:ℚ)^2 := by rw [h,hk,Int.cast_mul,pow_two]
  have sign : (x-(k:ℚ))*(x+(k:ℚ))=0 := by nlinarith only [hsq]
  rcases mul_eq_zero.mp sign with neg | pos
  · exact ⟨k,by linarith⟩
  · exact ⟨-k,by push_cast; linarith⟩

abbrev Point := ℚ × ℚ
def norm (c : ℕ) (x y : Point) : ℚ :=
  (x.1-y.1)^2+(c:ℚ)*(x.2-y.2)^2
def along (c : ℕ) (h : ℚ) (a b x : Point) : ℚ :=
  2*h*((b.1-a.1)*(x.1-a.1)+(c:ℚ)*(b.2-a.2)*(x.2-a.2))
def across (c : ℕ) (h : ℚ) (a b x : Point) : ℚ :=
  2*(c:ℚ)*h*((b.1-a.1)*(x.2-a.2)-(b.2-a.2)*(x.1-a.1))

theorem polarization (c : ℕ) (h : ℚ) (a b x : Point) :
    along c h a b x=h*norm c a b+h*norm c a x-h*norm c b x := by
  unfold along norm
  ring

theorem difference_norm (c : ℕ) (h : ℚ) (a b x y : Point) :
    (across c h a b x-across c h a b y)^2+
      (c:ℚ)*(along c h a b x-along c h a b y)^2=
      4*c*(h*norm c a b)*(h*norm c x y) := by
  unfold along across norm
  ring

/-- Fixing two sites produces an integral frame with common scale
4*c*length(a,b). This uses only the integral distance matrix and a rational
realization of its shape; the input coordinates may have arbitrary denominators. -/
theorem integral_frame {α : Type*} (S : Set α) (a b : α) (ha : a∈S) (hb : b∈S)
    (c : ℕ) (h : ℚ) (f : α → Point) (L : α → α → ℤ)
    (model : ∀ x∈S, ∀ y∈S, (L x y:ℚ)=h*norm c (f x) (f y)) :
    ∃ site : α → ℤ × ℤ, ∀ x∈S, ∀ y∈S,
      ((site x).1-(site y).1)^2 + (c:ℤ)*((site x).2-(site y).2)^2 =
        4*(c:ℤ)*L a b*L x y := by
  classical
  let U (x : α) := L a b+L a x-L b x
  have hu (x : α) (hx : x∈S) : (U x:ℚ)=along c h (f a) (f b) (f x) := by
    change ((L a b+L a x-L b x:ℤ):ℚ)=_
    push_cast
    rw [model a ha b hb,model a ha x hx,model b hb x hx,polarization]
  have hv (x : α) (hx : x∈S) : ∃ z : ℤ, (z:ℚ)=across c h (f a) (f b) (f x) := by
    apply integer_of_square (z:=(c:ℤ)*(4*L a b*L a x-(U x)^2))
    have diff := difference_norm c h (f a) (f b) (f a) (f x)
    rw [←model a ha b hb,←model a ha x hx,←hu x hx] at diff
    have az : across c h (f a) (f b) (f a)=0 := by simp [across]
    have uz : along c h (f a) (f b) (f a)=0 := by simp [along]
    rw [az,uz] at diff
    push_cast
    nlinarith only [diff]
  let V (x : α) : ℤ := if hx : x∈S then (hv x hx).choose else 0
  have hv' (x : α) (hx : x∈S) : (V x:ℚ)=across c h (f a) (f b) (f x) := by
    simpa only [V,dif_pos hx] using (hv x hx).choose_spec
  refine ⟨fun x => (V x,U x),?_⟩
  intro x hx y hy
  change (V x-V y)^2+(c:ℤ)*(U x-U y)^2=_
  have diff := difference_norm c h (f a) (f b) (f x) (f y)
  rw [←hv' x hx,←hv' y hy,←hu x hx,←hu y hy,←model a ha b hb,←model x hx y hy] at diff
  exact_mod_cast diff

end Erdos132.RationalNormFrame

#print axioms Erdos132.RationalNormFrame.integer_of_square
#print axioms Erdos132.RationalNormFrame.difference_norm
#print axioms Erdos132.RationalNormFrame.integral_frame
