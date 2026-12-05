import W34GraphMoments

/-! # Two labels in each fiber of an odd group -/

open scoped BigOperators

namespace W34TwoLabelMoments

variable {B K : Type*} [AddCommGroup B] [Fintype B] [CommRing K]

def pairEval {D E : Type*} [Add E] (a b : D) (w : D → E) : E := w a + w b

def tripleAt (a b c d e f : K) (n : ℕ) : K :=
  pairEval a b fun u => pairEval c d fun v => pairEval e f fun w => (u+v-w)^n

def doubledAt (a b c d : K) (n : ℕ) : K :=
  pairEval a b fun u => pairEval c d fun v => (u+u-v)^n

theorem tripleAt_one (a b c d e f : K) :
    tripleAt a b c d e f 1 = 4*((a+b)+(c+d)-(e+f)) := by
  dsimp [tripleAt,pairEval]
  ring

theorem doubledAt_one (a b c d : K) :
    doubledAt a b c d 1 = 4*(a+b)-2*(c+d) := by
  dsimp [doubledAt,pairEval]
  ring

theorem tripleAt_two (a b c d e f : K) :
    tripleAt a b c d e f 2 =
    4*((a^2+b^2)+(c^2+d^2)+(e^2+f^2)) +
    4*((a+b)*(c+d)-(a+b)*(e+f)-(c+d)*(e+f)) := by
  dsimp [tripleAt,pairEval]
  ring

theorem doubledAt_two (a b c d : K) :
    doubledAt a b c d 2 = 8*(a^2+b^2)+2*(c^2+d^2)-4*(a+b)*(c+d) := by
  dsimp [doubledAt,pairEval]
  ring

theorem sum_last (w : B → K) (i r : B) : (∑ j : B, w (i+j-r)) = ∑ j : B, w j := by
  calc
    _ = ∑ j : B, w (j+(i-r)) := by
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      abel
    _ = _ := W34GraphMoments.sum_shift w (i-r)

theorem sum_double_last (w : B → K) (r : B)
    (hd : Function.Bijective (fun i : B => i+i)) :
    (∑ i : B, w (i+i-r)) = ∑ i : B, w i := by
  let e : B ≃ B := Equiv.ofBijective (fun i : B => i+i) hd
  calc
    _ = ∑ i : B, w (i+(-r)) := by
      simpa [e, sub_eq_add_neg] using e.sum_comp (fun i : B => w (i+(-r)))
    _ = _ := W34GraphMoments.sum_shift w (-r)

def fiberMoment (x y : B → K) (r : B) (n : ℕ) : K :=
  (∑ i : B, ∑ j : B, tripleAt (x i) (y i) (x j) (y j) (x (i+j-r)) (y (i+j-r)) n) +
   ∑ i : B, doubledAt (x i) (y i) (x (i+i-r)) (y (i+i-r)) n

theorem fiberMoment_one (x y : B → K) (r r' : B)
    (hd : Function.Bijective (fun i : B => i+i)) :
    fiberMoment x y r 1 = fiberMoment x y r' 1 := by
  let s := fun i => x i+y i
  simp only [fiberMoment,tripleAt_one,doubledAt_one]
  change (∑ i : B, ∑ j : B, 4*(s i+s j-s (i+j-r))) +
    (∑ i : B, (4*s i-2*s (i+i-r))) =
    (∑ i : B, ∑ j : B, 4*(s i+s j-s (i+j-r'))) +
    (∑ i : B, (4*s i-2*s (i+i-r')))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_last, sum_double_last s _ hd]

theorem fiberMoment_two (x y : B → K) (r r' : B) (v : K)
    (hs : ∀ i, x i + y i = v) (hd : Function.Bijective (fun i : B => i+i)) :
    fiberMoment x y r 2 = fiberMoment x y r' 2 := by
  let t := fun i => (x i)^2+(y i)^2
  simp only [fiberMoment,tripleAt_two,doubledAt_two,hs]
  change (∑ i : B, ∑ j : B, (4*(t i+t j+t (i+j-r))+4*(v*v-v*v-v*v))) +
    (∑ i : B, (8*t i+2*t (i+i-r)-4*v*v)) =
    (∑ i : B, ∑ j : B, (4*(t i+t j+t (i+j-r'))+4*(v*v-v*v-v*v))) +
    (∑ i : B, (8*t i+2*t (i+i-r')-4*v*v))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_last, sum_double_last t _ hd]

section Field

variable {L : Type*} [Field L]

theorem pair_eq_or_swap (a b u v : L) (h2 : (2 : L) ≠ 0)
    (hs : a+b=u+v) (ht : a^2+b^2=u^2+v^2) :
    (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by
  have hp0 : (2 : L)*(a*b-u*v)=0 := by linear_combination (a+b+u+v)*hs - ht
  have hp := (mul_eq_zero.mp hp0).resolve_left h2
  have hz : (a-u)*(a-v)=0 := by linear_combination a*hs - hp
  rcases mul_eq_zero.mp hz with hu | hv
  · have h := sub_eq_zero.mp hu
    refine Or.inl ⟨h, ?_⟩
    linear_combination hs - sub_eq_zero.mpr h
  · have h := sub_eq_zero.mp hv
    refine Or.inr ⟨h, ?_⟩
    linear_combination hs - sub_eq_zero.mpr h

theorem pair_profile_constant (x y : B → L) (hd : Function.Bijective (fun i : B => i+i))
    (κ b₁ b₂ : L) (hκ : κ ≠ 0) (h2 : (2 : L) ≠ 0)
    (h₁ : ∀ r, fiberMoment x y r 1 = b₁ + κ*(x r+y r))
    (h₂ : ∀ r, fiberMoment x y r 2 = b₂ + κ*((x r)^2+(y r)^2)) (r r' : B) :
    (x r=x r' ∧ y r=y r') ∨ (x r=y r' ∧ y r=x r') := by
  have hs (i j : B) : x i+y i=x j+y j := by
    have h := fiberMoment_one x y i j hd
    rw [h₁ i, h₁ j] at h
    exact mul_left_cancel₀ hκ (add_left_cancel h)
  apply pair_eq_or_swap _ _ _ _ h2 (hs r r')
  have h := fiberMoment_two x y r r' (x r+y r) (fun i => hs i r) hd
  rw [h₂ r, h₂ r'] at h
  exact mul_left_cancel₀ hκ (add_left_cancel h)

end Field

end W34TwoLabelMoments
