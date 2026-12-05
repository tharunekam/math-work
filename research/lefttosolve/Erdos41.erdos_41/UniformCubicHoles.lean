module
prelude
public import CubicHoles
public import FiniteColumnCompactness

@[expose] public section
namespace Erdos41.UniformCubicHoles
open CubicHoles FiniteColumnCompactness

/-- Choose a pointwise limit of a sequence of sets of natural numbers. -/
theorem diagonal_sets (A : Nat → Nat → Prop) :
    ∃B : Nat → Prop,∀k N,∃t,N≤t ∧ ∀j,j<k → (B j ↔ A t j) := by
  classical
  let g := fun t j => if A t j then 1 else 0
  have bound (t j : Nat) : g t j≤1 := by by_cases h : A t j <;> simp [g,h]
  obtain ⟨f,hf⟩ := diagonal g (fun _ => 1) bound
  refine ⟨fun j => f j=1,fun k N => ?_⟩
  obtain ⟨t,late,match_⟩ := hf k N
  refine ⟨t,late,fun j hj => ?_⟩
  change f j=1 ↔ A t j
  rw [match_ j hj]
  by_cases h : A t j <;> simp [g,h]

private theorem sum_bound (u : List Nat) {x : Nat} (hx : x∈u) : x≤u.sum := by
  induction u with
  | nil => simp at hx
  | cons a u ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|ht
    · exact Nat.le_add_right _ _
    · have h := ih ht; omega

theorem b3_limit {A : Nat → Nat → Prop} {B : Nat → Prop} (valid : ∀t,ListTripleBridge.Unique (A t))
    (match_ : ∀k N,∃t,N≤t ∧ ∀j,j<k → (B j ↔ A t j)) : ListTripleBridge.Unique B := by
  intro u v hu hv lenU lenV eq
  obtain ⟨t,_,agree⟩ := match_ (u.sum+v.sum+1) 0
  apply valid t u v _ _ lenU lenV eq
  · intro x hx
    exact (agree x (by have h := sum_bound u hx; omega)).mp (hu _ hx)
  · intro x hx
    exact (agree x (by have h := sum_bound v hx; omega)).mp (hv _ hx)

def Empty (A : Nat → Prop) (H k : Nat) : Prop := ∀x,A x → k^3≤x → (k+H)^3≤x

/-- A finite upper bound on the first missing run exists uniformly over
all B₃ sets, with only the starting rank and requested run length fixed. -/
theorem finite (H N : Nat) : ∃T,∀A : Nat → Prop,ListTripleBridge.Unique A →
    ∃k,N≤k ∧ k≤T ∧ Empty A H k := by
  apply Classical.byContradiction
  intro none
  have adversary (T : Nat) : ∃A : Nat → Prop,ListTripleBridge.Unique A ∧
      ¬∃k,N≤k ∧ k≤T ∧ Empty A H k := by
    have neg : ¬∀A : Nat → Prop,ListTripleBridge.Unique A → ∃k,N≤k ∧ k≤T ∧ Empty A H k :=
      fun yes => none ⟨T,yes⟩
    obtain ⟨A,bad⟩ := Classical.not_forall.mp neg
    by_cases valid : ListTripleBridge.Unique A
    · exact ⟨A,valid,fun found => bad (fun _ => found)⟩
    · exact False.elim (bad (fun assumed => False.elim (valid assumed)))
  let A := fun T => Classical.choose (adversary T)
  have adv (T : Nat) : ListTripleBridge.Unique (A T) ∧ ¬∃k,N≤k ∧ k≤T ∧ Empty (A T) H k :=
    Classical.choose_spec (adversary T)
  obtain ⟨B,agree⟩ := diagonal_sets A
  obtain ⟨k,after,hole⟩ := empty_run B (b3_limit (fun T => (adv T).1) agree) H N
  obtain ⟨t,large,points⟩ := agree ((k+H)^3) k
  apply (adv t).2
  refine ⟨k,after,large,fun x active above => ?_⟩
  by_cases outside : (k+H)^3≤x
  · exact outside
  · exact hole x ((points x (by omega)).mpr active) above

end Erdos41.UniformCubicHoles
#print axioms Erdos41.UniformCubicHoles.finite
#print axioms Erdos41.UniformCubicHoles.b3_limit
