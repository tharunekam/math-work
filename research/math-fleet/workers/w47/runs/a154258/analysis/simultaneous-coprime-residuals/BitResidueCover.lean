module

prelude
public import CoreResidueCover
public import Init.Data.Nat.Bitwise.Lemmas
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.BitCover
open A154258.ResidueCertificate

/-- Even actions exhibit a contradictory assumption. Odd actions name a strictly earlier node. -/
def validStep (atom : Nat → Condition) (mask : Nat → Nat) (i : Nat) (action : Nat × Nat) : Bool :=
  let a := action.1
  let j := action.2 / 2
  if action.2 % 2 = 0 then
    decide ((mask i).testBit j = true ∧ (atom j).modulus = (atom a).modulus ∧
      (atom j).residue ≠ (atom a).residue)
  else
    decide (j < i ∧ mask j &&& (mask i ||| 2^a) = mask j)

def validNode (atom : Nat → Condition) (mask row : Nat → Nat) (bad : Nat → List Nat)
    (actions : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  decide ((actions i).map Prod.fst = bad (row i)) && (actions i).all (validStep atom mask i)

private theorem subset_step {left right a b : Nat} (eq : left &&& (right ||| 2^a) = left)
    (bit : left.testBit b = true) : right.testBit b = true ∨ a=b := by
  have h := congrArg (fun m : Nat => m.testBit b) eq
  change (left &&& (right ||| 2^a)).testBit b = left.testBit b at h
  rw [Nat.testBit_and, bit, Bool.true_and, Nat.testBit_or, Nat.testBit_two_pow] at h
  rcases Bool.or_eq_true_iff.mp h with r | v
  · exact Or.inl r
  · exact Or.inr (of_decide_eq_true v)

theorem covered (atom : Nat → Condition) (mask row : Nat → Nat) (bad : Nat → List Nat)
    (actions : Nat → List (Nat × Nat)) (root : Nat)
    (checks : ∀ i, i ≤ root → validNode atom mask row bad actions i = true)
    (empty : mask root = 0) (n : Nat) :
    ∃ r, ∀ a ∈ bad r, ¬holds n (atom a) := by
  classical
  have walk (i : Nat) : i ≤ root → (∀ b, (mask i).testBit b = true → holds n (atom b)) →
      ∃ r, ∀ a ∈ bad r, ¬holds n (atom a) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro bound known
      rcases Classical.em (∀ a ∈ bad (row i), ¬holds n (atom a)) with clear | obstructed
      · exact ⟨_,clear⟩
      have hit : ∃ a, a ∈ bad (row i) ∧ holds n (atom a) := by
        apply Classical.byContradiction
        intro h
        exact obstructed (fun a mem t => h ⟨a,mem,t⟩)
      obtain ⟨a,mem,t⟩ := hit
      have valid := checks i bound
      unfold validNode at valid
      obtain ⟨same,plan⟩ := Bool.and_eq_true_iff.mp valid
      rw [← of_decide_eq_true same] at mem
      obtain ⟨v,present,rootEq⟩ := List.mem_map.mp mem
      subst a
      have check := List.all_eq_true.mp plan v present
      unfold validStep at check
      rcases Classical.em (v.2 % 2 = 0) with isContradiction | isContradiction
      · rw [if_pos isContradiction] at check
        obtain ⟨active,modEq,resNe⟩ := of_decide_eq_true check
        have earlier := known _ active
        unfold holds at earlier t
        rw [modEq] at earlier
        exact False.elim (resNe (earlier.symm.trans t))
      · rw [if_neg isContradiction] at check
        obtain ⟨lt,subset⟩ := of_decide_eq_true check
        apply ih _ lt (Nat.le_trans (Nat.le_of_lt lt) bound)
        intro b hb
        rcases subset_step subset hb with old | e
        · exact known _ old
        · exact e ▸ t
  apply walk root (Nat.le_refl _)
  intro b h
  rw [empty] at h
  simp at h

#print axioms covered
end A154258.ResidueCertificate.BitCover
