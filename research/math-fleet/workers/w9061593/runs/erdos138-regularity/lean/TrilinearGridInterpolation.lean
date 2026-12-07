import TwoAnchorMultiaffine

namespace E138Regularity.Higher
open Classical

def oneTuple {K : Type*} (z:K) : Fin 1 → K := Fin.cons z (fun i : Fin 0 => Fin.elim0 i)

/-- Two shared index anchors determine the multiaffine model on an entire
Cartesian product. The one-variable affine coefficients may depend on both
other coordinates in an arbitrary way. -/
theorem reconstruct_trilinear_grid {K : Type*} [Field K] (I : Set K) (s t : K)
    (hs : s∈I) (ht : t∈I) (hne : s≠t) (F : K → K → K → K)
    (axisX : ∀ y∈I, ∀ z∈I, ∃ a b:K, ∀ x∈I, F x y z=a*x+b)
    (axisY : ∀ x∈I, ∀ z∈I, ∃ a b:K, ∀ y∈I, F x y z=a*y+b)
    (axisZ : ∀ x∈I, ∀ y∈I, ∃ a b:K, ∀ z∈I, F x y z=a*z+b) :
    ∃ P : AxisPolynomial K 3, ∀ x∈I, ∀ y∈I, ∀ z∈I,
      axisPolynomialValue 3 P (Fin.cons x (Fin.cons y (oneTuple z))) = F x y z := by
  have denom : t-s≠0 := sub_ne_zero.mpr hne.symm
  have each (x:K) (hx:x∈I) :
      ∃ P : AxisPolynomial K 2, ∀ y∈I, ∀ z∈I,
        axisPolynomialValue 2 P (Fin.cons y (oneTuple z))=F x y z := by
    obtain ⟨a,b,lo⟩ := axisZ x hx s hs
    obtain ⟨c,d,hi⟩ := axisZ x hx t ht
    refine ⟨joinAxis s t 1 (a,b) (c,d), ?_⟩
    intro y hy z hz
    rw [joinAxis_eval]
    change ((t-y)*(z*a+b)+(y-s)*(z*c+d))/(t-s)=F x y z
    rw [mul_comm z a, mul_comm z c, ← lo z hz, ← hi z hz]
    obtain ⟨m,b',line⟩ := axisY x hx z hz
    rw [line s hs, line t ht, line y hy]
    field_simp [denom] <;> ring
  obtain ⟨Ps,lo⟩ := each s hs
  obtain ⟨Pt,hi⟩ := each t ht
  refine ⟨joinAxis s t 2 Ps Pt, ?_⟩
  intro x hx y hy z hz
  rw [joinAxis_eval, lo y hy z hz, hi y hy z hz]
  obtain ⟨m,b,line⟩ := axisX y hy z hz
  rw [line s hs, line t ht, line x hx]
  field_simp [denom] <;> ring

end E138Regularity.Higher
