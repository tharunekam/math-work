import Mathlib

namespace W163.TiltedAffine

variable {R : Type*} [Ring R]

def defect (p : R) : R := p * p - p

theorem polarization (p d e : R) :
    defect (p + d + e) - defect (p + d) - defect (p + e) + defect p =
      d * e + e * d := by
  unfold defect
  noncomm_ring

theorem cubeCross (p d e : R)
    (h0 : defect p = 0) (hd : defect (p + d) = 0)
    (he : defect (p + e) = 0) (hde : defect (p + d + e) = 0) :
    d * e + e * d = 0 := by
  have h := polarization p d e
  rw [hde, hd, he, h0] at h
  simpa using h.symm

theorem singletonRelation (p e : R) :
    defect (p + e) - defect p - defect e = p * e + e * p := by
  unfold defect
  noncomm_ring

theorem centralSquare (p e : R) (h : p * e + e * p = e * e + e) :
    p * (e * e) = (e * e) * p := by
  apply sub_eq_zero.mp
  calc
    p * (e * e) - (e * e) * p =
        (p * e + e * p) * e - e * (p * e + e * p) := by noncomm_ring
    _ = 0 := by rw [h]; noncomm_ring

theorem kernelStep {V : Type*} [Zero V] (f : V → V) (S : Set V)
    (hs : ∃ x ∈ S, x ≠ 0) (hf : ∀ x ∈ S, f x ∈ S)
    (hn : ∀ x, f (f x) = 0) : ∃ x ∈ S, x ≠ 0 ∧ f x = 0 := by
  obtain ⟨x, hx, hne⟩ := hs
  by_cases h : f x = 0
  · exact ⟨x, hx, hne, h⟩
  · exact ⟨f x, hf x hx, h, hn x⟩

#print axioms polarization
#print axioms cubeCross
#print axioms singletonRelation
#print axioms centralSquare
#print axioms kernelStep

end W163.TiltedAffine
