prelude
import RamseyPaleyListQuotient
import Init.Data.Function

namespace Erdos77PaleyPatternUnion

open Erdos77PaleyBase Erdos77PaleyCompression Erdos77PaleyQuotient

def mark (j : Fin 7) : Fin 3 := if j.val<5 then 0 else if j.val=5 then 1 else 2
private theorem row_tag : ∀ j b : Fin 7, small j b.val → mark b=mark j := by
  unfold small
  decide +kernel

abbrev Pattern (s : Nat) := Fin s → Fin 3
abbrev Word (s : Nat) := Fin s → Fin 7

def bounded {s K : Nat} {α : Type} (E : α → Word s) : Prop :=
  ∀ I : Fin s → Fin 7, ∀ f : Fin (K+1) → α, Function.Injective f →
    ¬ (∀ a i, small (I i) (E (f a) i).val)

private theorem rep_cast {β : Type} {M : β → Type} {p : β} (z : Sigma M) (h : z.1=p) :
    Sigma.mk p (h ▸ z.2) = z := by
  cases z
  cases h
  rfl

/-- Product witnesses single out a unique isolate pattern, so the same list budget
is available independently in every pattern. Distinct inputs remain distinct. -/
theorem assemble {s K : Nat} (M : Pattern s → Type) (E : (p : Pattern s) → M p → Word s)
    (tags : ∀ p x i, mark (E p x i)=p i) (inj : ∀ p, Function.Injective (E p))
    (bound : ∀ p, bounded (K:=K) (E p)) :
    Function.Injective (fun z : (p : Pattern s) × M p => E z.1 z.2) ∧
      bounded (K:=K) (fun z : (p : Pattern s) × M p => E z.1 z.2) := by
  constructor
  · rintro ⟨p,x⟩ ⟨q,y⟩ h
    have he : p=q := funext (fun i => (tags p x i).symm.trans ((congrArg mark (congrFun h i)).trans (tags q y i)))
    subst q
    exact congrArg (Sigma.mk p) (inj p h)
  · intro I f hf box
    let p : Pattern s := fun i => mark (I i)
    have hp (a : Fin (K+1)) : (f a).1=p := funext (fun i => ((tags _ _ i).symm.trans (row_tag _ _ (box a i))))
    let g (a : Fin (K+1)) : M p := (hp a) ▸ (f a).2
    have rep (a) : Sigma.mk p (g a) = f a := rep_cast (f a) (hp a)
    have hg : Function.Injective g := fun a b h => hf ((rep a).symm.trans ((congrArg (Sigma.mk p) h).trans (rep b)))
    apply bound p I g hg
    intro a i
    have h := congrArg (fun z : (p : Pattern s) × M p => E z.1 z.2 i) (rep a)
    rw [show E p (g a) i=E (f a).1 (f a).2 i from h]
    exact box a i

end Erdos77PaleyPatternUnion
#print axioms Erdos77PaleyPatternUnion.assemble
