import TwoByTwoCentralizer

namespace BealCM
open RankTwo

/-- A determinant-one quartic inertia matrix cannot be scalar at odd residual
characteristic. The two identities would force its scalar square to equal both
one and minus one. -/
theorem quartic_nonscalar {K : Type*} [Field K] (h₂ : (2:K) ≠ 0)
    (A : M K) (ha : A*A = -1) (hd : A.det=1) :
    ∀ t : K, A ≠ t • (1 : M K) := by
  intro t ht
  rw [ht] at ha hd
  have h₀ := congrArg (fun N : M K => N 0 0) ha
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h₀
  simp [Matrix.det_fin_two, Matrix.one_apply] at hd
  apply h₂
  linear_combination h₀ - hd

/-- In the tame local case arithmetic Frobenius over F9 commutes with the
quartic inertia generator. Its unramified quadratic CM intertwiner also
commutes with inertia and anticommutes with Frobenius. Commutativity of the
centralizer contradicts these relations over the original residual field. -/
theorem tame_three_incompatible_with_CM {K : Type*} [Field K] (h₂ : (2:K) ≠ 0)
    (A R S : M K) (ha : A*A = -1) (hd : A.det=1)
    (hR : R.det≠0) (hS : S.det≠0)
    (hAR : A*R=R*A) (hAS : A*S=S*A) (hanti : S*R= -(R*S)) : False := by
  have hcomm := centralizer_commutes A R S (quartic_nonscalar h₂ A ha hd) hAR hAS
  have he : R*S= -(R*S) := hcomm.trans hanti
  have hz : R*S=0 := by
    ext i j
    change (R*S) i j=0
    have hij := congrArg (fun N : M K => N i j) he
    change (R*S) i j = -((R*S) i j) at hij
    apply (mul_eq_zero.mp ?_).resolve_left h₂
    linear_combination hij
  have hdet := congrArg Matrix.det hz
  simpa [Matrix.det_mul, hR, hS] using hdet

/-- For an F9 residue field the tame Frobenius action raises the inertia
generator to the ninth power. A squared-negative-identity generator has
fourth power one and its ninth power is itself. -/
theorem tame_three_of_frobenius_ninth {K : Type*} [Field K] (h₂ : (2:K) ≠ 0)
    (A R S : M K) (ha : A*A = -1) (hd : A.det=1)
    (hR : R.det≠0) (hS : S.det≠0)
    (hFr : R*A=A^9*R) (hAS : A*S=S*A) (hanti : S*R= -(R*S)) : False := by
  have hfour : A^4=1 := calc
    A^4 = (A*A)*(A*A) := by noncomm_ring
    _ = 1 := by rw [ha]; simp
  have hnine : A^9=A := calc
    A^9 = A^4*A^4*A := by noncomm_ring
    _ = A := by rw [hfour]; simp
  rw [hnine] at hFr
  exact tame_three_incompatible_with_CM h₂ A R S ha hd hR hS hFr.symm hAS hanti

#print axioms quartic_nonscalar
#print axioms tame_three_incompatible_with_CM
#print axioms tame_three_of_frobenius_ninth
end BealCM
