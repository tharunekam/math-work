import Mathlib.Tactic

namespace MO515077.TraceRigidity

variable {R : Type*} [CommRing R]

abbrev Vector (R : Type*) := R × R

/-- Action of the traceless matrix with entries (a,b;c,−a). -/
def act (a b c : R) (v : Vector R) : Vector R :=
  (a*v.1+b*v.2, c*v.1-a*v.2)

def scale (r : R) (v : Vector R) : Vector R := (r*v.1,r*v.2)

theorem square (a b c : R) (v : Vector R) :
    act a b c (act a b c v) = scale (a*a+b*c) v := by
  apply Prod.ext <;> simp only [act, scale] <;> ring

theorem anticommutator (a b c h k l : R) (v : Vector R) :
    act a b c (act h k l v) + act h k l (act a b c v) =
      scale (2*a*h+b*l+c*k) v := by
  apply Prod.ext <;> change _ + _ = _ <;> dsimp [act,scale] <;> ring

private theorem act_zero (a b c : R) : act a b c (0 : Vector R) = 0 := by
  apply Prod.ext <;> simp [act]

private theorem scale_zero (v : Vector R) : scale (0:R) v = 0 := by
  apply Prod.ext <;> simp [scale]

private theorem scale_one (v : Vector R) : scale (1:R) v = v := by
  apply Prod.ext <;> simp [scale]

private theorem scale_neg (v : Vector R) : scale (-1:R) v = -v := by
  apply Prod.ext <;> simp [scale]

theorem from_entries (a b c h k l : R)
    (detA : a*(-a)-b*c = 1) (detB : (1+h)*(1-h)-k*l = 1)
    (traceAB : (a*(1+h)+b*l)+(c*k+(-a)*(1-h)) = 1) :
    a*a+b*c = -1 ∧ h*h+k*l = 0 ∧ 2*a*h+b*l+c*k = 1 := by
  refine ⟨?_,?_,?_⟩
  · linear_combination -detA
  · linear_combination -detB
  · linear_combination traceAB

/-- Put A=(a,b;c,−a), N=(h,k;l,−h) and B=I+N. For v=Nw and u=Av, the two
columns have the exact actions of the registered S and T under A and B.
The identities require no assumption on two or on the characteristic. -/
theorem basis_actions (a b c h k l : R) (w : Vector R)
    (detA : a*(-a)-b*c = 1) (detB : (1+h)*(1-h)-k*l = 1)
    (traceAB : (a*(1+h)+b*l)+(c*k+(-a)*(1-h)) = 1) :
    let v := act h k l w
    let u := act a b c v
    act a b c u = -v ∧ v + act h k l v = v ∧ u + act h k l u = u+v := by
  obtain ⟨hA,hN,hAN⟩ := from_entries _ _ _ _ _ _ detA detB traceAB
  dsimp only
  let v := act h k l w
  change act a b c (act a b c v) = -v ∧ v+act h k l v = v ∧
    act a b c v + act h k l (act a b c v) = act a b c v + v
  have nv : act h k l v = 0 := by
    change act h k l (act h k l w) = 0
    rw [square, hN, scale_zero]
  have both := anticommutator a b c h k l v
  rw [nv, act_zero, zero_add, hAN, scale_one] at both
  exact ⟨by rw [square, hA, scale_neg], by rw [nv, add_zero], by rw [both]⟩

#print axioms square
#print axioms anticommutator
#print axioms from_entries
#print axioms basis_actions

end MO515077.TraceRigidity
