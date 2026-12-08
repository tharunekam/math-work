import ConicExceptionalCore
import ConicParameterRootSoundness
import ConicQuadraticPinSoundness

namespace Erdos132.ConicFiber
open Erdos132.ConicFrame (Diagram xrow yrow)
open Erdos132.ConicParameterCover (Packet certified root_covered)
open Erdos132.RealRootCover (val)

theorem signed_exceptional_original_box (C : Diagram) (p : Packet) (models : List Model)
    (cover : certified p=true) (alignment : complete p models=true)
    (verified : ∀ m∈models,signedPins C m.fiber=true) (t : ℝ) (root : val t p.p=0) :
    ∃ m∈models,∀ i,i<7 →
      let a:=val t (xrow C i)
      let b:=val t (yrow C i)
      let q:=val t C.common
      let x:=(2*a+b)/(6*q)
      let y:=(Real.sqrt 3*b)/(6*q)
      let c:=center m.fiber i
      ((c.1:ℝ)-3≤10000000000*x ∧ 10000000000*x≤(c.1:ℝ)+3) ∧
        ((c.2:ℝ)-3≤10000000000*y ∧ 10000000000*y≤(c.2:ℝ)+3) := by
  obtain ⟨b,hb,real,lo,hi⟩:=root_covered p cover t root
  have present:=List.all_eq_true.mp alignment b hb
  simp only [real,Bool.not_true,Bool.false_or] at present
  obtain ⟨m,member,ok⟩:=List.any_eq_true.mp present
  have identity : m.fiber.D=p.den ∧ m.fiber.lo=b.lo ∧ m.fiber.hi=b.hi:=of_decide_eq_true ok
  have region : (m.fiber.lo:ℝ)≤m.fiber.D*t ∧ m.fiber.D*t≤(m.fiber.hi:ℝ) := by
    rw [identity.1,identity.2.1,identity.2.2]
    exact ⟨lo,hi⟩
  exact ⟨m,member,fun i h=>signed_pin_enclosed C m.fiber (verified m member) t region i h⟩

end Erdos132.ConicFiber
#print axioms Erdos132.ConicFiber.signed_exceptional_original_box
