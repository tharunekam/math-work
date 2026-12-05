import W34GraphConstraint

/-! # Signed centroids for a transversal to an additive quotient -/

open scoped BigOperators

namespace W34QuotientCentroid

open W34GroupSigned W34GroupTest W34GraphMoments W34GraphConstraint

variable {D G C : Type*} [AddCommGroup D] [Fintype D] [DecidableEq D]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup C]

def fiberWeight (π : G →+ D) (l : G →+ C) (r : D) (x : G) : C :=
  if π x=r then l x else 0

omit [AddCommGroup D] [DecidableEq D] [AddCommGroup G] [Fintype G] in
theorem sum_section {u : D → G} {A : Finset G} (hu : Function.Injective u)
    (ha : A=Finset.univ.image u) (w : G → C) :
    (∑ a ∈ A, w a) = ∑ i : D, w (u i) := by
  rw [ha,Finset.sum_image hu.injOn]

theorem quotient_centroid {A : Finset G} (hB3 : IsB3 A) (hS : signedSupport A=Finset.univ)
    (π : G →+ D) (l : G →+ C) (u : D → G) (hu : ∀ i, π (u i)=i)
    (ha : A=Finset.univ.image u) (r : D) :
    Fintype.card D • (∑ i : D, l (u i)) +
      ((2:ℤ) • (∑ i : D, l (u i)) - ∑ i : D, l (u (i+i-r))) =
      (2:ℤ) • (∑ x : G, fiberWeight π l r x) + (2*(A.card:ℤ)-2) • l (u r) := by
  classical
  have hinj : Function.Injective u := (show Function.LeftInverse π u from hu).injective
  have h := perfect_test hB3 hS (fiberWeight π l r)
  simp only [sum_section hinj ha] at h
  have htr : (∑ i : D, ∑ j : D, ∑ k : D, fiberWeight π l r (u i+u j-u k)) =
      Fintype.card D • (∑ i : D, l (u i)) := by
    simpa only [fiberWeight,map_sub,map_add,hu,Function.comp_apply] using triple_moment (l ∘ u) r
  have hdb : (∑ i : D, ∑ j : D, fiberWeight π l r (u i+u i-u j)) =
      (2:ℤ) • (∑ i : D, l (u i)) - ∑ i : D, l (u (i+i-r)) := by
    simpa only [fiberWeight,map_sub,map_add,hu,Function.comp_apply] using doubled_moment (l ∘ u) r
  rw [htr,hdb] at h
  simpa only [fiberWeight,hu,Finset.sum_ite_eq',Finset.mem_univ,if_true] using h

theorem equal_scaled_coordinates {A : Finset G} (hB3 : IsB3 A)
    (hS : signedSupport A=Finset.univ) (π : G →+ D) (l : G →+ C)
    (u : D → G) (hu : ∀ i, π (u i)=i) (ha : A=Finset.univ.image u) (r a : D)
    (hc : (∑ x : G, fiberWeight π l (r+a+a) x)=∑ x : G, fiberWeight π l r x) :
    (2*(A.card:ℤ)-2) • l (u (r+a+a))=(2*(A.card:ℤ)-2) • l (u r) := by
  have h := quotient_centroid hB3 hS π l u hu ha (r+a+a)
  have h' := quotient_centroid hB3 hS π l u hu ha r
  have hs := doubled_coset_sum (l ∘ u) r a
  change (∑ x : D, l (u (x+x-(r+a+a)))) = ∑ x : D, l (u (x+x-r)) at hs
  rw [hs,hc] at h
  exact add_left_cancel (h.symm.trans h')

end W34QuotientCentroid
