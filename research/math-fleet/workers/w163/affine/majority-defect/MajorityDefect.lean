import Mathlib

namespace W163.MajorityDefect

variable {R : Type*} [Ring R]
def br (x y : R) : R := x*y-y*x

theorem jacobi (x y z : R) :
    br x (br y z) + br y (br z x) + br z (br x y) = 0 := by
  unfold br
  noncomm_ring

theorem centralExtract (x y z d : R) (hxy : br x y = 0)
    (hyz : br y z = d) (hzx : br z x = 0) : br x d = 0 := by
  have h := jacobi x y z
  rw [hxy, hyz, hzx] at h
  simpa [br] using h

theorem defectCommutes (p : R) : br p (p*p-p) = 0 := by
  unfold br
  noncomm_ring

theorem baseCentral (p e d : R) (he : br e d = 0)
    (hp : br (p+e) d = 0) : br p d = 0 := by
  calc
    br p d = br (p+e) d - br e d := by unfold br; noncomm_ring
    _ = 0 := by rw [hp, he]; simp

theorem majorityPair (a b c : ℚ) (ha : a ≤ 1/4) (hb : b ≤ 1/2)
    (hc : c ≤ 1/2) (h : 1 < a+b+c)
    (hb' : b = 1/2 ∨ b ≤ 1/4) (hc' : c = 1/2 ∨ c ≤ 1/4) :
    b = 1/2 ∧ c = 1/2 := by
  constructor
  · rcases hb' with he | he
    · exact he
    · exfalso; linarith
  · rcases hc' with he | he
    · exact he
    · exfalso; linarith

#print axioms jacobi
#print axioms centralExtract
#print axioms defectCommutes
#print axioms baseCentral
#print axioms majorityPair

end W163.MajorityDefect
