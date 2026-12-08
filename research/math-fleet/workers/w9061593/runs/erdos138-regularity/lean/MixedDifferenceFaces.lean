import Mathlib

/-! Splitting an alternating finite rectangle into lower-dimensional genuine faces. -/
namespace OMA.MixedDifferenceFaces
open Finset
open scoped BigOperators

variable {ι X V K : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V]

private theorem has_missing (S : Finset ι) (h : S ≠ univ) : ∃ i, i ∉ S := by
  classical
  by_contra! h'
  exact h (eq_univ_of_forall h')

noncomputable def missing (S : Finset ι) : Option ι :=
  if h : S = univ then none else some (Classical.choose (has_missing S h))

private theorem missing_ne_of_some {S : Finset ι} {i : ι}
    (h : missing S = some i) : i ∉ S := by
  classical
  by_cases top : S = univ
  · simp [missing, top] at h
  · have same : Classical.choose (has_missing S top) = i := by simpa [missing, top] using h
    rw [← same]
    exact Classical.choose_spec (has_missing S top)

def vertex (S : Finset ι) (a x : ι → X) : ι → X :=
  fun i => if i ∈ S then x i else a i

private theorem vertex_top (a x : ι → X) : vertex univ a x = x := by
  funext i
  simp [vertex]

omit [Fintype ι] in
private theorem vertex_update {S : Finset ι} {i : ι} (h : i ∉ S)
    (a x : ι → X) (y : X) : vertex S a (Function.update x i y) = vertex S a x := by
  funext j
  by_cases e : j = i
  · subst j
    simp [vertex, h]
  · simp [vertex, Function.update_of_ne e]

noncomputable def term (F : (ι → X) → K → V) (a x : ι → X) (z : K)
    (S : Finset ι) : V :=
  ((-1 : ℤ) ^ (Fintype.card ι - S.card)) • F (vertex S a x) z

noncomputable def mixed (F : (ι → X) → K → V) (a x : ι → X) (z : K) : V :=
  ∑ S : Finset ι, term F a x z S

/-- Assign each proper mask to exactly one coordinate which it omits. -/
noncomputable def face (F : (ι → X) → K → V) (a x : ι → X) (z : K) (i : ι) : V :=
  -(∑ S : Finset ι, if missing S = some i then term F a x z S else 0)

theorem face_independent (F : (ι → X) → K → V) (a x : ι → X) (z : K)
    (i : ι) (y : X) : face F a (Function.update x i y) z i = face F a x z i := by
  classical
  unfold face
  congr 1
  apply sum_congr rfl
  intro S _
  by_cases h : missing S = some i
  · simp only [if_pos h, term, vertex_update (missing_ne_of_some h)]
  · simp only [if_neg h]

private theorem one_assignment (S : Finset ι) (v : V) :
    (∑ i : ι, if missing S = some i then v else 0) = if S = univ then 0 else v := by
  classical
  by_cases top : S = univ <;> simp [missing, top]

theorem value_eq_mixed_add_faces (F : (ι → X) → K → V) (a x : ι → X) (z : K) :
    F x z = mixed F a x z + ∑ i : ι, face F a x z i := by
  classical
  let g : Finset ι → V := term F a x z
  have all : g univ = F x z := by simp [g, term, vertex_top]
  have part : (∑ i : ι, face F a x z i) =
      -(∑ S : Finset ι, if S = univ then 0 else g S) := by
    simp only [face, Finset.sum_neg_distrib]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl (fun S _ => one_assignment S (g S))
  have sep : (∑ S : Finset ι, g S) =
      (∑ S : Finset ι, if S = univ then g S else 0) +
      (∑ S : Finset ι, if S = univ then 0 else g S) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro S _
    by_cases h : S = univ <;> simp [h]
  change F x z = (∑ S : Finset ι, g S) + ∑ i : ι, face F a x z i
  rw [part, sep, add_neg_cancel_right]
  simpa using all.symm

variable [Field K] [Module K V]

/-- Three actual affine row values suffice; the interpolated face depends
on horizontal coordinates alone. -/
theorem reconstruct_two_heights (F : (ι → X) → K → V) (a x : ι → X)
    (z z₁ z₂ : K) (hne : z₂ ≠ z₁) (c slope : V)
    (hz : mixed F a x z = c + z • slope)
    (h₁ : mixed F a x z₁ = c + z₁ • slope)
    (h₂ : mixed F a x z₂ = c + z₂ • slope) :
    F x z = (∑ i : ι, face F a x z i) +
      ((z₂-z)/(z₂-z₁)) • mixed F a x z₁ + ((z-z₁)/(z₂-z₁)) • mixed F a x z₂ := by
  let l := (z₂-z)/(z₂-z₁)
  let r := (z-z₁)/(z₂-z₁)
  have den : z₂-z₁ ≠ 0 := sub_ne_zero.mpr hne
  have unit : l+r=1 := by dsimp [l,r]; field_simp [den]; ring
  have linear : l*z₁+r*z₂=z := by dsimp [l,r]; field_simp [den]; ring
  have row : mixed F a x z = l • mixed F a x z₁ + r • mixed F a x z₂ := by
    rw [hz, h₁, h₂]
    calc
      c + z • slope = (l+r) • c + (l*z₁+r*z₂) • slope := by rw [unit, linear, one_smul]
      _ = _ := by simp only [smul_add, add_smul, smul_smul]; abel
  change F x z = (∑ i : ι, face F a x z i) + l • mixed F a x z₁ + r • mixed F a x z₂
  calc
    F x z = mixed F a x z + ∑ i : ι, face F a x z i := value_eq_mixed_add_faces F a x z
    _ = _ := by rw [row]; abel

end OMA.MixedDifferenceFaces
