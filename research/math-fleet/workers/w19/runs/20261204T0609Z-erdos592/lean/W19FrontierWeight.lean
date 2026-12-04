/- SPDX-License-Identifier: Apache-2.0
Chronological pending marked subtree heights rank by an ordinal sum taken
from the end backwards. All heights and quotas below are finite.
-/
import W19OmegaRows
namespace W19FrontierWeight
open Ordinal Set
noncomputable section

abbrev Frontier := List ℕ
abbrev unitWeight (h : ℕ) : Ordinal.{0} := (ω : Ordinal.{0})^h

def weight : Frontier → Ordinal.{0}
  | [] => 0
  | h::tail => weight tail+unitWeight h

/-- All marked siblings still pending after descending one first marked
branch of height h and using the same raw interior quota r at each node. -/
def batch : ℕ → ℕ → Frontier
  | 0,_ => []
  | h+1,r => batch h r ++ List.replicate r h

theorem weight_append (a b : Frontier) : weight (a++b)=weight b+weight a := by
  induction a with
  | nil => simp [weight]
  | cons h t ih => simp only [List.cons_append,weight,ih,add_assoc]

theorem weight_replicate (h r : ℕ) : weight (List.replicate r h)=unitWeight h*(r : Ordinal) := by
  induction r with
  | zero => simp [weight]
  | succ r ih => simp only [List.replicate_succ,weight,ih,Nat.cast_succ,mul_add_one]

theorem batch_weight (h r : ℕ) :
    weight (batch (h+1) r)=unitWeight h*(r : Ordinal)+weight (batch h r) := by
  rw [batch,weight_append,weight_replicate]

theorem batch_lt (h r : ℕ) : weight (batch h r)<unitWeight h := by
  induction h with
  | zero => simp [batch,weight]
  | succ h ih =>
    rw [batch_weight]
    calc unitWeight h*(r : Ordinal)+weight (batch h r)
        < unitWeight h*(r : Ordinal)+unitWeight h := (isNormal_add_right _).strictMono ih
      _ = unitWeight h*((r : Ordinal)+1) := (mul_add_one _ _).symm
      _ < unitWeight h*ω := mul_lt_mul_of_pos_left
        (by simpa only [Nat.cast_succ] using natCast_lt_omega0 (r+1)) (pow_pos omega0_pos _)
      _ = unitWeight (h+1) := (pow_succ _ _).symm

theorem descent (F : Frontier) (h r : ℕ) : weight (batch h r++F)<weight (h::F) := by
  rw [weight_append,weight]
  exact (isNormal_add_right _).strictMono (batch_lt h r)

def Step (new old : Frontier) : Prop :=
  ∃ h r tail, old=h::tail ∧ new=batch h r++tail

theorem wellFounded : WellFounded Step := by
  apply Subrelation.wf (r:=fun a b : Frontier => weight a<weight b) _ (InvImage.wf weight wellFounded_lt)
  rintro _ _ ⟨h,r,F,rfl,rfl⟩
  exact descent F h r

theorem leading_le (h r : ℕ) : unitWeight h*(r : Ordinal)≤weight (batch (h+1) r) := by
  rw [batch_weight]
  exact le_self_add

def coneBound (F : Frontier) := (ω : Ordinal.{0})^(weight F)

theorem positive_cofinal (F : Frontier) (h : ℕ) :
    IsLUB (Set.range (fun r : ℕ => weight (batch (h+1) r++F))) (weight ((h+1)::F)) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨r,rfl⟩
    exact (descent F _ r).le
  · intro b ub
    change weight F+unitWeight h*ω≤b
    apply ((isNormal_add_right (weight F)).comp (isNormal_mul_right (pow_pos omega0_pos h))).le_iff_forall_le
      isSuccLimit_omega0 |>.mpr
    intro z hz
    obtain ⟨r,rfl⟩ := lt_omega0.mp hz
    have bound := ub (Set.mem_range_self r)
    rw [weight_append] at bound
    exact (add_le_add_right (leading_le h r) _).trans bound

/-- Enough arbitrarily large quotas suffice. This version takes the
ordered cone bound directly as input, avoiding a separate supremum. -/
theorem positive_cone (F : Frontier) (h : ℕ) (A : Ordinal.{0})
    (stages : ∀ k : ℕ, ∃ r≥k,coneBound (batch (h+1) r++F)≤A) :
    coneBound ((h+1)::F)≤A := by
  change (ω : Ordinal.{0})^(weight F+unitWeight h*ω)≤A
  apply ((isNormal_opow one_lt_omega0).comp ((isNormal_add_right (weight F)).comp
    (isNormal_mul_right (pow_pos omega0_pos h)))).le_iff_forall_le isSuccLimit_omega0 |>.mpr
  intro z hz
  obtain ⟨k,rfl⟩ := lt_omega0.mp hz
  obtain ⟨r,kr,bound⟩ := stages k
  unfold coneBound at bound
  rw [weight_append] at bound
  apply le_trans _ bound
  apply opow_le_opow_right omega0_pos
  apply (isNormal_add_right (weight F)).monotone
  exact ((isNormal_mul_right (pow_pos omega0_pos h)).monotone (Nat.cast_le.mpr kr)).trans (leading_le h r)

theorem leaf_cone (F : Frontier) : coneBound (0::F)=coneBound F*ω := by
  simp only [coneBound,weight,unitWeight,pow_zero,opow_add_one]

end
end W19FrontierWeight
