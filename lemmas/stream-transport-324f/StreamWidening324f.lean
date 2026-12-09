import StreamRun324f
import WitegPruneTransport
import WitegDecodedTransport

/-! An accepted guarded search remains accepted if every upper-bound
directive is widened to six slabs, preserving the cutoff and the search tree. -/

namespace StreamRelabel324f
open WitegForest WitegDecodedTransport WitegNumericInstructions

theorem widens (F : Nat → Nat → Bool) : Widens F :=
  fun price c s d hd _ h => WitegPruneTransport.action_done_eight F price c s d hd h

theorem broaden_run {F : Nat → Nat → Bool} {w e cut old new : Nat} {m : Mode}
    (h : Rel old new) (ok : WitegDyadicSingle.run F w e m cut old = true) :
    WitegDyadicSingle.run F w e m cut new = true := run_rel (widens F) h ok

def Aligned (cell : Nat) (input : Option (Nat × Nat)) : Prop :=
  ∃ old, input = some (cell % 128, old) ∧ Rel old (expand (cell >>> 7))

def PairwiseInputs {α : Type} (decodeInput : α → Option (Nat × Nat)) : List Nat → List α → Prop
  | [], [] => True
  | c :: cs, x :: xs => Aligned c (decodeInput x) ∧ PairwiseInputs decodeInput cs xs
  | _, _ => False

theorem packed_of_accepted (m : Mode) (w cell : Nat) {input : Option (Nat × Nat)}
    (h : Aligned cell input) (ok : runDecoded m w input = true) : test m w cell = true := by
  obtain ⟨old,rfl,rel⟩ := h
  exact broaden_run rel ok

theorem verify_of_accepted {α : Type} (decodeInput : α → Option (Nat × Nat)) (m : Mode)
    (ws cs : List Nat) (xs : List α)
    (h : PairwiseInputs decodeInput cs xs)
    (ok : verifyWith (fun w x => runDecoded m w (decodeInput x)) ws xs = true) :
    verify m ws cs = true := by
  induction ws generalizing cs xs with
  | nil =>
    cases cs <;> cases xs <;> first | rfl | contradiction
  | cons w ws ih =>
    cases cs with
    | nil => cases xs <;> first | contradiction | simp [verifyWith] at ok
    | cons c cs =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        change (_ && _) = true at ok ⊢
        rw [Bool.and_eq_true] at ok ⊢
        exact ⟨packed_of_accepted m w c h.1 ok.1, ih cs xs h.2 ok.2⟩

#print axioms broaden_run
#print axioms packed_of_accepted
#print axioms verify_of_accepted
end StreamRelabel324f
