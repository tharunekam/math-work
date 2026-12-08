import CommonTrueOriginalAnchorCube

namespace E138Regularity.PhysicalProbeSampling
open Finset

/-- A finite, explicit host threshold for all successive original-axis
selections. It depends only on the initial density and the number of
selected axes. -/
noncomputable def originalAnchorThreshold (d : ℝ) (n : ℕ) : ℕ :=
  1+∑ i : Fin n, ⌈max (16/trueAnchorDensity d i.val) (8192/(trueAnchorDensity d i.val)^3)⌉₊

theorem original_anchor_threshold_room {d : ℝ} (dp : 0<d) {n J : ℕ}
    (large : originalAnchorThreshold d n≤J) (k : ℕ) (hk : k<n) :
    16≤trueAnchorDensity d k*(J:ℝ) ∧ 8192≤(trueAnchorDensity d k)^3*(J:ℝ) := by
  classical
  let term (i : Fin n) := ⌈max (16/trueAnchorDensity d i.val) (8192/(trueAnchorDensity d i.val)^3)⌉₊
  let i : Fin n := ⟨k,hk⟩
  have bound : term i≤∑ j : Fin n, term j :=
    Finset.single_le_sum (f:=term) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have enough : term i≤J := bound.trans ((Nat.le_add_left _ _).trans large)
  have cost : max (16/trueAnchorDensity d k) (8192/(trueAnchorDensity d k)^3)≤(J:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast enough)
  have pos := true_anchor_density_pos dp k
  constructor
  · rw [mul_comm]
    exact (div_le_iff₀ pos).mp ((le_max_left _ _).trans cost)
  · rw [mul_comm]
    exact (div_le_iff₀ (pow_pos pos 3)).mp ((le_max_right _ _).trans cost)

/-- An omitted switch retains the original coordinate; false and true
select the first and second actual fixed value. -/
def performOriginalAnchorWord {I : Type*} [DecidableEq I] {J : ℕ}
    (sw : I → Option Bool) : List (I × Fin J × Fin J) → (I → Fin J) → (I → Fin J)
  | [],w => w
  | (i,s,t)::rest,w => performOriginalAnchorWord sw rest
      (match sw i with | none => w | some false => Function.update w i s | some true => Function.update w i t)

theorem all_original_anchor_assignments_marked {I : Type*} [DecidableEq I] {J : ℕ}
    {S : Finset (I → Fin J)} (sw : I → Option Bool) (labels : List (I × Fin J × Fin J))
    (w : I → Fin J) (full : OriginalAnchorCube S labels w) :
    performOriginalAnchorWord sw labels w∈S := by
  induction labels generalizing w with
  | nil => exact full
  | cons a rest ih =>
    rcases a with ⟨i,s,t⟩
    obtain ⟨old,left,right⟩ := full
    cases h : sw i with
    | none => simpa only [performOriginalAnchorWord,h] using ih w old
    | some bit =>
      cases bit with
      | false => simpa only [performOriginalAnchorWord,h] using ih _ left
      | true => simpa only [performOriginalAnchorWord,h] using ih _ right

end E138Regularity.PhysicalProbeSampling
