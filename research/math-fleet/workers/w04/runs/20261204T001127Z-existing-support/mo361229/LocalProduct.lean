import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Pi
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.Algebra.Group.Units.Basic

/-!
# Recovering the factors of a product of local rings

A nonzero idempotent is primitive when the only idempotents below it in the
order `f * e = f` are zero and itself. In an arbitrary product of nonzero
commutative local rings these are precisely the coordinate indicators.
An abstract ring equivalence therefore permutes the indices and acts
coordinatewise by ring equivalences. No topology or finiteness is used.
-/

namespace LocalProduct

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Minimality among nonzero idempotents for the usual idempotent order. -/
def Primitive (e : A) : Prop :=
  e * e = e ∧ e ≠ 0 ∧ ∀ f : A, f * f = f → f * e = f → f = 0 ∨ f = e

theorem eq_zero_or_eq_one [IsLocalRing A] {a : A} (ha : a * a = a) :
    a = 0 ∨ a = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one
      (a := a) (b := 1 - a) (by rw [add_comm, sub_add_cancel]) with hu | hu
  · exact Or.inr (hu.mul_left_cancel (ha.trans (mul_one a).symm))
  · apply Or.inl
    apply hu.mul_left_cancel
    simp [sub_mul, ha]

theorem map_primitive (F : A ≃+* B) {e : A} (he : Primitive e) :
    Primitive (F e) := by
  obtain ⟨hid, hn, hmin⟩ := he
  refine ⟨by rw [← map_mul, hid], fun hz => hn (F.injective (hz.trans (map_zero F).symm)), ?_⟩
  intro b hb hbe
  have hb' : F.symm b * F.symm b = F.symm b := by rw [← map_mul, hb]
  have hbe' : F.symm b * e = F.symm b := by
    apply F.injective
    simpa using hbe
  rcases hmin _ hb' hbe' with h | h
  · exact Or.inl (by simpa using congrArg F h)
  · exact Or.inr (by simpa using congrArg F h)

variable {I J : Type*} {R : I → Type*} {S : J → Type*}
variable [∀ i, CommRing (R i)] [∀ j, CommRing (S j)]

/-- Insert a value in one coordinate, with zero in all other coordinates. -/
noncomputable def place (i : I) (a : R i) : ∀ j, R j := by
  classical
  exact Pi.single i a

@[simp] theorem place_same (i : I) (a : R i) : place i a i = a := by
  classical
  simp [place]

@[simp] theorem place_other {i j : I} (a : R i) (h : j ≠ i) : place i a j = 0 := by
  classical
  simp [place, Pi.single_eq_of_ne h]

/-- The idempotent cutting out one factor. -/
noncomputable def indicator (R : I → Type*) [∀ i, CommRing (R i)] (i : I) : ∀ j, R j :=
  place i 1

@[simp] theorem indicator_same (i : I) : indicator R i i = 1 := place_same i 1

@[simp] theorem indicator_other {i j : I} (h : j ≠ i) : indicator R i j = 0 :=
  place_other 1 h

theorem indicator_mul (i : I) (x : ∀ j, R j) :
    indicator R i * x = place i (x i) := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    simp [Pi.mul_apply]
  · simp [Pi.mul_apply, h]

variable [∀ i, IsLocalRing (R i)] [∀ j, IsLocalRing (S j)]

theorem indicator_ne_zero (i : I) : indicator R i ≠ 0 := by
  intro h
  exact one_ne_zero (by simpa using congrFun h i : (1 : R i) = 0)

theorem indicator_injective : Function.Injective (indicator R) := by
  intro i j h
  by_contra hij
  exact one_ne_zero (by simpa [hij] using congrFun h i : (1 : R i) = 0)

theorem indicator_primitive (i : I) : Primitive (indicator R i) := by
  refine ⟨by rw [indicator_mul, indicator_same]; rfl, indicator_ne_zero i, ?_⟩
  intro f hf hle
  have hfi := eq_zero_or_eq_one (congrFun hf i : f i * f i = f i)
  have hoff (j : I) (h : j ≠ i) : f j = 0 := by
    simpa [Pi.mul_apply, h] using (congrFun hle j).symm
  rcases hfi with h | h
  · left
    funext j
    by_cases hj : j = i
    · subst j; exact h
    · exact hoff j hj
  · right
    funext j
    by_cases hj : j = i
    · subst j; simpa using h
    · simp [hoff j hj, hj]

theorem primitive_iff {e : ∀ i, R i} : Primitive e ↔ ∃ i, e = indicator R i := by
  constructor
  · rintro ⟨hid, hn, hmin⟩
    classical
    have hex : ∃ i, e i ≠ 0 := by
      by_contra! hall
      exact hn (funext hall)
    obtain ⟨i, hi⟩ := hex
    have h1 := (eq_zero_or_eq_one (congrFun hid i : e i * e i = e i)).resolve_left hi
    have hle : indicator R i * e = indicator R i := by rw [indicator_mul, h1]; rfl
    exact ⟨i, ((hmin _ (indicator_primitive i).1 hle).resolve_left (indicator_ne_zero i)).symm⟩
  · rintro ⟨i, rfl⟩
    exact indicator_primitive i

variable (F : (∀ i, R i) ≃+* (∀ j, S j))

private noncomputable def imageIndex (i : I) : J :=
  Classical.choose (primitive_iff.mp (map_primitive F (indicator_primitive i)))

private theorem map_indicator_aux (i : I) :
    F (indicator R i) = indicator S (imageIndex F i) :=
  Classical.choose_spec (primitive_iff.mp (map_primitive F (indicator_primitive i)))

private theorem imageIndex_left (i : I) : imageIndex F.symm (imageIndex F i) = i := by
  apply indicator_injective (R := R)
  rw [← map_indicator_aux, ← map_indicator_aux, F.symm_apply_apply]

/-- The bijection of factors determined by the action on primitive idempotents. -/
noncomputable def indexEquiv : I ≃ J where
  toFun := imageIndex F
  invFun := imageIndex F.symm
  left_inv := imageIndex_left F
  right_inv := imageIndex_left F.symm

theorem map_indicator (i : I) : F (indicator R i) = indicator S (indexEquiv F i) :=
  map_indicator_aux F i

omit [∀ i, IsLocalRing (R i)] [∀ j, IsLocalRing (S j)] in
private theorem evaluate_place {i : I} {j : J} (h : F (indicator R i) = indicator S j)
    (x : ∀ k, R k) : F (place i (x i)) j = F x j := by
  rw [← indicator_mul, map_mul, h, Pi.mul_apply, indicator_same, one_mul]

/-- Restrict an abstract product isomorphism to the matched coordinate rings. -/
noncomputable def factorEquiv (i : I) : R i ≃+* S (indexEquiv F i) where
  toFun a := F (place i a) (indexEquiv F i)
  invFun b := F.symm (place (indexEquiv F i) b) i
  left_inv a := by
    have h : F.symm (indicator S (indexEquiv F i)) = indicator R i := by
      rw [← map_indicator, F.symm_apply_apply]
    simpa using evaluate_place F.symm h (F (place i a))
  right_inv b := by
    simpa using evaluate_place F (map_indicator F i) (F.symm (place (indexEquiv F i) b))
  map_mul' a b := by
    simpa [Pi.mul_apply] using evaluate_place F (map_indicator F i) (place i a * place i b)
  map_add' a b := by
    simpa [Pi.add_apply] using evaluate_place F (map_indicator F i) (place i a + place i b)

/-- The induced map on each factor agrees with the original map on every tuple. -/
theorem factorEquiv_apply (i : I) (x : ∀ k, R k) :
    factorEquiv F i (x i) = F x (indexEquiv F i) :=
  evaluate_place F (map_indicator F i) x

end LocalProduct
