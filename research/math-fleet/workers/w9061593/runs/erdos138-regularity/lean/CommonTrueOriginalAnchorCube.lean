import TrueAnchorsInAnyOriginalAxis

namespace E138Regularity.PhysicalProbeSampling
open Finset

/-- Each selected axis may be left in its original position, set to its
first fixed value, or set to its second fixed value. All resulting sites
belong to the initial marked set. -/
def OriginalAnchorCube {I : Type*} [DecidableEq I] {J : ℕ} (S : Finset (I → Fin J)) :
    List (I × Fin J × Fin J) → (I → Fin J) → Prop
  | [], w => w∈S
  | (i,s,t)::rest,w => OriginalAnchorCube S rest w ∧
      OriginalAnchorCube S rest (Function.update w i s) ∧
      OriginalAnchorCube S rest (Function.update w i t)

def trueAnchorDensity (d : ℝ) : ℕ → ℝ
  | 0 => d
  | n+1 => (trueAnchorDensity d n)^3/196608

theorem true_anchor_density_pos {d : ℝ} (dp : 0<d) (n : ℕ) : 0<trueAnchorDensity d n := by
  induction n with
  | zero => exact dp
  | succ n ih => exact div_pos (pow_pos ih 3) (by norm_num)

/-- Positive density of genuine original sites with a common binary pair
on every specified axis. All three choices on every processed axis can
be combined freely, without requiring a product subset at the start.
The exact surviving density after r axes is the r-fold iteration of
d mapped to d cubed divided by 196608. -/
theorem common_true_original_anchor_cube {I : Type*} [Fintype I] [DecidableEq I] {J : ℕ}
    (axes : List I) (S : Finset (I → Fin J)) {d : ℝ} (dp : 0<d) (jp : 0<J)
    (mass : d*(Fintype.card (I → Fin J):ℝ)≤S.card)
    (room : ∀ n<axes.length, 16≤trueAnchorDensity d n*(J:ℝ) ∧
      8192≤(trueAnchorDensity d n)^3*(J:ℝ)) :
    ∃ labels : List (I × Fin J × Fin J), labels.map Prod.fst=axes ∧
      (∀ a∈labels, a.2.1≠a.2.2) ∧ ∃ T : Finset (I → Fin J),
        trueAnchorDensity d axes.length*(Fintype.card (I → Fin J):ℝ)≤T.card ∧
        ∀ w∈T, OriginalAnchorCube S labels w := by
  induction axes with
  | nil =>
    exact ⟨[],rfl,by simp,S,mass,fun _ h => h⟩
  | cons i rest ih =>
    have earlier : ∀ n<rest.length, 16≤trueAnchorDensity d n*(J:ℝ) ∧
        8192≤(trueAnchorDensity d n)^3*(J:ℝ) := fun n hn => room n (Nat.lt_succ_of_lt hn)
    obtain ⟨labels,shape,distinct,U,umass,previous⟩ := ih earlier
    have limits := room rest.length (Nat.lt_succ_self _)
    obtain ⟨s,t,unequal,T,extra,atSites⟩ :=
      select_true_anchors_in_original_axis i U (true_anchor_density_pos dp rest.length) jp umass limits.1 limits.2
    refine ⟨(i,s,t)::labels,?_,?_,T,extra,?_⟩
    · simp only [List.map_cons,shape]
    · intro a mem
      rcases List.mem_cons.mp mem with found|later
      · subst a
        exact unequal
      · exact distinct a later
    · intro w hw
      obtain ⟨old,left,right⟩ := atSites w hw
      exact ⟨previous _ old,previous _ left,previous _ right⟩

end E138Regularity.PhysicalProbeSampling
