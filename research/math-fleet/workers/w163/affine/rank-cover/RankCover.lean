import Mathlib

namespace W163.RankCover

theorem coset_cover_of_maximal {H : Type*} [AddCommGroup H]
    (B : Set H) (U : AddSubgroup H)
    (hzero : (0 : H) ∈ B)
    (hmax : ∀ x : H, x ∉ U → ¬ (∀ u ∈ U, x + u ∉ B)) :
    ∀ x : H, ∃ u ∈ U, x + u ∈ B := by
  intro x
  classical
  by_cases hx : x ∈ U
  · refine ⟨-x, U.neg_mem hx, ?_⟩
    simpa using hzero
  · by_contra hn
    apply hmax x hx
    intro u hu hb
    exact hn ⟨u, hu, hb⟩

theorem restriction_cover {H V : Type*} [Add H]
    (E : H → V → V → ZMod 2) (h u : H) (v w : V)
    (hadd : E (h+u) v w = E h v w + E u v w)
    (hu : E u v w = 0) :
    E (h+u) v w = E h v w := by
  rw [hadd, hu, add_zero]

theorem defect_third_difference {R : Type*} [Ring R] (p a b c : R) :
    ((p+a+b+c)*(p+a+b+c)-(p+a+b+c))
      - ((p+a+b)*(p+a+b)-(p+a+b))
      - ((p+a+c)*(p+a+c)-(p+a+c))
      - ((p+b+c)*(p+b+c)-(p+b+c))
      + ((p+a)*(p+a)-(p+a))
      + ((p+b)*(p+b)-(p+b))
      + ((p+c)*(p+c)-(p+c))
      - (p*p-p) = 0 := by
  noncomm_ring

theorem dimension_budget (n d s t w z : ℕ)
    (hd : 1 ≤ d) (hs : s ≤ 2*(d-1))
    (hw : n ≤ (s+3)*w) (hz : w ≤ z+2*t)
    (hn : (2*d+1)*(d+2*t-1) < n) : d ≤ z := by
  by_contra h
  have hws : w ≤ d+2*t-1 := by omega
  have hss : s+3 ≤ 2*d+1 := by omega
  have hh := Nat.mul_le_mul hss hws
  omega

theorem wedge_detects_pair {V : Type*}
    (f g : V → ZMod 2) (x y : V)
    (hfx : f x = 1) (hfy : f y = 0)
    (hgx : g x = 0) (hgy : g y = 1) :
    f x * g y + f y * g x = 1 := by
  simp [hfx, hfy, hgx, hgy]

#print axioms coset_cover_of_maximal
#print axioms restriction_cover
#print axioms defect_third_difference
#print axioms dimension_budget
#print axioms wedge_detects_pair

end W163.RankCover
