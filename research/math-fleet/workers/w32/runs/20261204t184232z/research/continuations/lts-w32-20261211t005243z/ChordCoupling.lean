import Mathlib

namespace Fleet661

/-- Chord coupling gives equality of actual normalized residual vectors. -/
theorem chordCoupling_residual (a b c d x y t : ℤ)
    (h : x-y=t*((a-c)^2+(b-d)^2)) :
    x-(a*(t*(a-c))+b*(t*(b-d))) =
      y-(c*(t*(a-c))+d*(t*(b-d))) ∧
    1-(a*(t*(b-d))-b*(t*(a-c))) =
      1-(c*(t*(b-d))-d*(t*(a-c))) := by
  constructor
  · linear_combination h
  · ring

/-- The coupled scalar schedule realizes the required chord displacement. -/
theorem chordCoupling_schedule (M Q c k0 L x y j k : ℤ)
    (hQ : Q=5*M) (h : x-y=4*M*c*(k0+5*(L-1))) :
    x+4*c*Q*j-(y+4*c*Q*k)=4*M*c*(k0+5*(L-1+j-k)) := by
  subst Q
  linear_combination h

/-- Equal norm and equal perpendicular projection fix the squared parallel projection. -/
theorem chordCoupling_projection_square (a b c d u v : ℤ)
    (hn : a^2+b^2=c^2+d^2) (hp : a*v-b*u=c*v-d*u) :
    (a*u+b*v)^2=(c*u+d*v)^2 := by
  calc
    (a*u+b*v)^2=(a^2+b^2)*(u^2+v^2)-(a*v-b*u)^2 := by ring
    _=(c^2+d^2)*(u^2+v^2)-(c*v-d*u)^2 := by rw [hn,hp]
    _=(c*u+d*v)^2 := by ring

/-- At a nonzero pin the parallel and perpendicular projections recover the axis. -/
theorem chordCoupling_projection_injective (a b c d u v : ℤ)
    (hz : u^2+v^2≠0) (hr : a*u+b*v=c*u+d*v)
    (hi : a*v-b*u=c*v-d*u) : a=c ∧ b=d := by
  have ha : (a-c)*(u^2+v^2)=0 := by linear_combination u*hr+v*hi
  have hb : (b-d)*(u^2+v^2)=0 := by linear_combination v*hr-u*hi
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hz),
    sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hz)⟩

/-- Three equal-norm axes sharing a perpendicular projection include a repeated axis. -/
theorem chordCoupling_projection_three (a b c d e f u v : ℤ)
    (hz : u^2+v^2≠0)
    (hn1 : a^2+b^2=c^2+d^2) (hn2 : a^2+b^2=e^2+f^2)
    (hp1 : a*v-b*u=c*v-d*u) (hp2 : a*v-b*u=e*v-f*u) :
    (a=c ∧ b=d) ∨ (a=e ∧ b=f) ∨ (c=e ∧ d=f) := by
  have hs1 := chordCoupling_projection_square a b c d u v hn1 hp1
  have hs2 := chordCoupling_projection_square a b e f u v hn2 hp2
  have h1 : (a*u+b*v-(c*u+d*v))*(a*u+b*v+(c*u+d*v))=0 := by
    linear_combination hs1
  have h2 : (a*u+b*v-(e*u+f*v))*(a*u+b*v+(e*u+f*v))=0 := by
    linear_combination hs2
  rcases mul_eq_zero.mp h1 with h1 | h1
  · exact Or.inl (chordCoupling_projection_injective a b c d u v hz (sub_eq_zero.mp h1) hp1)
  · rcases mul_eq_zero.mp h2 with h2 | h2
    · exact Or.inr (Or.inl (chordCoupling_projection_injective a b e f u v hz (sub_eq_zero.mp h2) hp2))
    · have hd : c*u+d*v=e*u+f*v := by linear_combination h1-h2
      exact Or.inr (Or.inr (chordCoupling_projection_injective c d e f u v hz hd (hp1.symm.trans hp2)))

/-- Three consecutive scalar values bound the gcd of a normalized spectrum. -/
theorem chordCoupling_second_difference (x w v : ℤ) :
    ((x+2*w)^2+v^2)-2*((x+w)^2+v^2)+(x^2+v^2)=2*w^2 := by
  ring

end Fleet661
