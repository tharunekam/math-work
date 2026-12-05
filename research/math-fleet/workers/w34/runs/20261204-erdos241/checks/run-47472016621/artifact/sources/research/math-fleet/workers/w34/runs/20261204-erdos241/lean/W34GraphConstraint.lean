import W34GraphMoments

/-! # The centroid identity for a perfect B3 graph -/

open scoped BigOperators

namespace W34GraphConstraint

open W34GroupSigned W34GroupTest W34GraphMoments

variable {B C : Type*} [AddCommGroup B] [Fintype B] [DecidableEq B]
    [AddCommGroup C] [Fintype C] [DecidableEq C]

omit [AddCommGroup B] [AddCommGroup C] [Fintype C] in
theorem card_labels (f : B → C) : (labels f).card=Fintype.card B := by
  classical
  have hi : Function.Injective (fun b : B => (b,f b)) := fun _ _ h => congrArg Prod.fst h
  rw [labels,Finset.card_image_of_injective _ hi,Finset.card_univ]

theorem graph_fiber_moment {f : B → C} (hB3 : IsB3 (labels f))
    (hS : signedSupport (labels f)=Finset.univ) (r : B) :
    (Fintype.card B) • (∑ i : B, f i) +
      ((2:ℤ) • (∑ i : B, f i) - ∑ i : B, f (i+i-r)) =
    (2*(Fintype.card B:ℤ)-2) • f r := by
  classical
  have h := perfect_test hB3 hS (weight (C:=C) r)
  rw [sum_weight,twice_group_sum_zero,zero_add,card_labels] at h
  simp only [sum_labels] at h
  change (∑ i : B, ∑ j : B, ∑ k : B, if i+j-k=r then f i+f j-f k else 0) +
    (∑ i : B, ∑ j : B, if i+i-j=r then f i+f i-f j else 0) =
    (2*(Fintype.card B:ℤ)-2) • (∑ i : B, if i=r then f i else 0) at h
  rw [triple_moment,doubled_moment] at h
  simpa using h

omit [DecidableEq B] [Fintype C] [DecidableEq C] in
theorem doubled_coset_sum (f : B → C) (b a : B) :
    (∑ x : B, f (x+x-(b+a+a))) = ∑ x : B, f (x+x-b) := by
  calc
    _ = ∑ x : B, f ((x+a)+(x+a)-(b+a+a)) :=
      (sum_shift (fun x => f (x+x-(b+a+a))) a).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      congr 1
      abel

theorem constant_on_double_coset {f : B → C} (hB3 : IsB3 (labels f))
    (hS : signedSupport (labels f)=Finset.univ) (b a : B) :
    (2*(Fintype.card B:ℤ)-2) • f (b+a+a) = (2*(Fintype.card B:ℤ)-2) • f b := by
  rw [← graph_fiber_moment hB3 hS (b+a+a), ← graph_fiber_moment hB3 hS b,
    doubled_coset_sum]

theorem constant_of_bijective_double {f : B → C} (hB3 : IsB3 (labels f))
    (hS : signedSupport (labels f)=Finset.univ)
    (hdouble : Function.Surjective (fun a : B => a+a)) (b d : B) :
    (2*(Fintype.card B:ℤ)-2) • f d = (2*(Fintype.card B:ℤ)-2) • f b := by
  obtain ⟨a,ha⟩ := hdouble (d-b)
  have hd : b+a+a=d := by
    change a+a=d-b at ha
    rw [add_assoc,ha]
    abel
  rw [← hd]
  exact constant_on_double_coset hB3 hS b a

end W34GraphConstraint
