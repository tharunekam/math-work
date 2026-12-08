import FaithfulControl
import Mathlib.GroupTheory.PGroup

namespace Rule30Control

open Rule30Idle (Bits)
open Function

instance finiteControlBits : (w : Nat) → Finite (Bits w)
  | 0 => inferInstanceAs (Finite Unit)
  | w+1 =>
    letI := finiteControlBits w
    inferInstanceAs (Finite (Bits w × Bool))

def represented (w : Nat) (e : Equiv.Perm (Bits w)) : Prop :=
  ∃ gs : List Gate, All (Gate.valid w) gs ∧ ∀ x, e x = action w (word gs) x

private theorem append_valid (w : Nat) : ∀ l r : List Gate,
    All (Gate.valid w) l → All (Gate.valid w) r → All (Gate.valid w) (l++r)
  | [],_,_,h => h
  | g::gs,r,hl,hr => by
    intro z hz
    cases hz with
    | head => exact hl _ (.head _)
    | tail _ ht => exact append_valid w gs r (fun _ hh => hl _ (.tail _ hh)) hr z ht

def legalGroup (w : Nat) : Subgroup (Equiv.Perm (Bits w)) where
  carrier := represented w
  one_mem' := by
    refine ⟨[],?_,?_⟩
    · intro g hg; cases hg
    · intro x; exact (pack_unpack w x).symm
  mul_mem' := by
    rintro p q ⟨l,hl,he⟩ ⟨r,hr,hf⟩
    refine ⟨l++r,append_valid w l r hl hr,?_⟩
    intro x
    change p (q x) = _
    rw [he,hf]
    change action w (word l) (pack w (word r (unpack w x))) = _
    rw [pack_action w (word l) (normal_of_word w l hl)]
    exact congrArg (pack w) (word_append l r (unpack w x)).symm
  inv_mem' := by
    rintro e ⟨gs,hg,he⟩
    obtain ⟨rs,subset,hback⟩ := inverse_word gs
    refine ⟨rs,(fun g hv => hg g (subset g hv)),?_⟩
    intro x
    apply e.injective
    change e (e.symm x) = e (action w (word rs) x)
    rw [Equiv.apply_symm_apply,he]
    change x = action w (word gs) (pack w (word rs (unpack w x)))
    rw [pack_action w (word gs) (normal_of_word w gs hg),hback,cancels_forward,pack_unpack]

private theorem perm_power (w : Nat) (g : Equiv.Perm (Bits w)) (n : Nat) (x : Bits w) :
    (g^n) x = Rule30Idle.iter (fun z => g z) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    exact congrArg (fun z => g z) ih

theorem legalGroup_two_group (w : Nat) : IsPGroup 2 (legalGroup w) := by
  intro g
  refine ⟨w,?_⟩
  apply Subtype.ext
  ext x
  change (g.val ^ (2^w)) x = x
  rw [perm_power]
  obtain ⟨gs,hg,he⟩ := g.property
  have eq : (fun x => g.val x) = action w (word gs) := funext he
  rw [eq]
  exact group_word_exponent w gs hg x

/-- Every valid physical word yields a concrete invertible element of the
finite control group; its inverse is obtained by reversing the gates. -/
theorem exists_asGroup (w : Nat) (gs : List Gate) (hv : All (Gate.valid w) gs) :
    ∃ e : legalGroup w, ∀ x, e.val x = action w (word gs) x := by
  obtain ⟨rs,hsub,hr⟩ := inverse_word gs
  have vr : All (Gate.valid w) rs := fun g hg => hv g (hsub g hg)
  let e : Equiv.Perm (Bits w) := {
    toFun := action w (word gs)
    invFun := action w (word rs)
    left_inv := by
      intro x
      change action w (word rs) (pack w (word gs (unpack w x))) = x
      rw [pack_action w _ (normal_of_word w rs vr),hr,cancels_backward,pack_unpack]
    right_inv := by
      intro x
      change action w (word gs) (pack w (word rs (unpack w x))) = x
      rw [pack_action w _ (normal_of_word w gs hv),hr,cancels_forward,pack_unpack] }
  exact ⟨⟨e,gs,hv,fun _ => rfl⟩,fun _ => rfl⟩

noncomputable def asGroup (w : Nat) (gs : List Gate) (hv : All (Gate.valid w) gs) : legalGroup w :=
  Classical.choose (exists_asGroup w gs hv)

theorem asGroup_apply (w : Nat) (gs : List Gate) (hv : All (Gate.valid w) gs) (x : Bits w) :
    (asGroup w gs hv).val x = action w (word gs) x :=
  Classical.choose_spec (exists_asGroup w gs hv) x

#print axioms legalGroup_two_group
#print axioms asGroup_apply

end Rule30Control
