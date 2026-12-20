prelude
import BinaryPermutation
import FaithfulControl

namespace Rule30Control

open Rule30Idle (Bits)
open Rule30BinaryTower (FiniteMap BinaryGroup Closed)

def legalPerm (w : Nat) (p : FiniteMap (Bits w)) : Prop :=
  ∃ gs : List Gate, All (Gate.valid w) gs ∧ ∀ x, p.forward x=action w (word gs) x

private theorem both_valid (w : Nat) : ∀ (l r : List Gate),
    All (Gate.valid w) l → All (Gate.valid w) r → All (Gate.valid w) (l++r)
  | [],_,_,hb => hb
  | g::gs,r,ha,hb => by
    intro x hx
    cases hx with
    | head => exact ha _ (.head _)
    | tail _ h => exact both_valid w gs r (fun y hy => ha y (.tail _ hy)) hb _ h

theorem legalPerm_closed (w : Nat) : Closed (legalPerm w) where
  unit := by
    refine ⟨[],?_,fun x => (pack_unpack w x).symm⟩
    intro g h
    cases h
  mul := by
    rintro p q ⟨l,hl,hp⟩ ⟨r,hr,hq⟩
    refine ⟨l++r,both_valid w l r hl hr,?_⟩
    intro x
    rw [FiniteMap.mul_action,hp,hq]
    change action w (word l) (pack w (word r (unpack w x)))=_
    rw [pack_action w _ (normal_of_word w l hl)]
    exact congrArg (pack w) (word_append l r (unpack w x)).symm
  inv := by
    rintro e ⟨gs,hg,he⟩
    obtain ⟨rs,sub,rev⟩ := inverse_word gs
    refine ⟨rs,(fun g hv => hg g (sub g hv)),?_⟩
    intro x
    have iden : e.forward (action w (word rs) x)=x := by
      rw [he]
      change action w (word gs) (pack w (word rs (unpack w x)))=x
      rw [pack_action w _ (normal_of_word w gs hg),rev,cancels_forward,pack_unpack]
    exact (congrArg e.backward iden).symm.trans (e.left _)

private def wordPermFrom (w : Nat) (gs rs : List Gate)
    (hv : All (Gate.valid w) gs) (hr : All (Gate.valid w) rs) (rev : word rs=back gs) :
    FiniteMap (Bits w) where
  forward := action w (word gs)
  backward := action w (word rs)
  left := by
    intro x
    change action w (word rs) (pack w (word gs (unpack w x)))=x
    rw [pack_action w _ (normal_of_word w rs hr),rev,cancels_backward,pack_unpack]
  right := by
    intro x
    change action w (word gs) (pack w (word rs (unpack w x)))=x
    rw [pack_action w _ (normal_of_word w gs hv),rev,cancels_forward,pack_unpack]

theorem exists_wordPerm (w : Nat) (gs : List Gate) (hg : All (Gate.valid w) gs) :
    ∃ p : FiniteMap (Bits w), ∀ x, p.forward x=action w (word gs) x := by
  obtain ⟨rs,sub,rev⟩ := inverse_word gs
  exact ⟨wordPermFrom w gs rs hg (fun g hv => hg g (sub g hv)) rev,fun _ => rfl⟩

noncomputable def wordPerm (w : Nat) (gs : List Gate) (hv : All (Gate.valid w) gs) :
    FiniteMap (Bits w) := Classical.choose (exists_wordPerm w gs hv)

theorem wordPerm_apply (w : Nat) (gs : List Gate) (hv : All (Gate.valid w) gs) :
    ∀ x, (wordPerm w gs hv).forward x=action w (word gs) x :=
  Classical.choose_spec (exists_wordPerm w gs hv)

theorem wordPerm_legal (w : Nat) (gs : List Gate) (hv : All (Gate.valid w) gs) :
    legalPerm w (wordPerm w gs hv) := ⟨gs,hv,wordPerm_apply w gs hv⟩

theorem legalPerm_triangular (w : Nat) (p : FiniteMap (Bits w)) (hp : legalPerm w p) :
    Rule30Idle.triangular w p.forward := by
  obtain ⟨gs,hg,he⟩ := hp
  rw [funext he]
  exact action_triangular w _ (normal_of_word w gs hg)

theorem wordPerm_append (w : Nat) (l r : List Gate) (hl : All (Gate.valid w) l)
    (hr : All (Gate.valid w) r) (hab : All (Gate.valid w) (l++r)) :
    wordPerm w (l++r) hab=wordPerm w l hl*wordPerm w r hr := by
  apply FiniteMap.ext_map
  intro x
  rw [FiniteMap.mul_action,wordPerm_apply,wordPerm_apply,wordPerm_apply]
  change _=action w (word l) (pack w (word r (unpack w x)))
  rw [pack_action w _ (normal_of_word w l hl)]
  exact congrArg (pack w) (word_append l r (unpack w x))

#print axioms legalPerm_closed
#print axioms wordPerm_apply
#print axioms legalPerm_triangular
#print axioms wordPerm_append

end Rule30Control
