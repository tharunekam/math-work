prelude
import BinaryTowerAlgebra
import Init.ByCases
import Init.RCases

namespace Rule30BinaryTower

variable {A : Type u} [BinaryGroup A]
local infixl:65 " ⊻ " => Bool.xor

private theorem shuffle (a b c d : Bool) : (a⊻b)⊻(c⊻d)=(a⊻c)⊻(b⊻d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem swap (a b : Bool) : a⊻b=b⊻a := by cases a <;> cases b <;> rfl

/-- A character of the index-two kernel can be made invariant under the
chosen other coset, while retaining a nonzero value and vanishing on the
intersection with the prescribed subgroup. -/
theorem invariant_kernel_character {P H : A → Prop} (hp : Closed P) (hh : Closed H)
    {c : A → Bool} (hc : Character P c) (h : A) (hpH : P h) (hhH : H h)
    (phase : c h=true) (f : A → Bool) (hf : Character (kernel P c) f)
    (vanish : ∀ x, H x → kernel P c x → f x=false) (witness : ∃ x, kernel P c x ∧ f x=true) :
    ∃ g : A → Bool, Character (kernel P c) g ∧
      (∀ x, H x → kernel P c x → g x=false) ∧ (∃ x, kernel P c x ∧ g x=true) ∧
      ∀ x, kernel P c x → g (conj h x)=g x := by
  by_cases invariant : ∀ x, kernel P c x → f (conj h x)=f x
  · exact ⟨f,hf,vanish,witness,invariant⟩
  let g := fun x => f x ⊻ f (conj h x)
  have lifts {x} (hx : kernel P c x) := kernel_conj hp hc hpH hx
  have twice : kernel P c (h*h) := ⟨hp.mul hpH hpH,by rw [hc _ _ hpH hpH,phase]; rfl⟩
  refine ⟨g,?_,?_,?_,?_⟩
  · intro x y hx hy
    change f (x*y) ⊻ f (conj h (x*y))=_
    rw [hf _ _ hx hy,conj_mul,hf _ _ (lifts hx) (lifts hy),shuffle]
  · intro x hx hk
    change f x ⊻ f (conj h x)=false
    rw [vanish _ hx hk,vanish _ (closed_conj hh hhH hx) (lifts hk)]
    rfl
  · apply Classical.byContradiction
    intro none
    apply invariant
    intro x hx
    cases a : f x <;> cases b : f (conj h x) <;> first | rfl | exfalso
    · apply none
      exact ⟨x,hx,by change f x ⊻ f (conj h x)=true; rw [a,b]; rfl⟩
    · apply none
      exact ⟨x,hx,by change f x ⊻ f (conj h x)=true; rw [a,b]; rfl⟩
  · intro x hx
    change f (conj h x) ⊻ f (conj h (conj h x))=_
    rw [conj_twice,char_conj (kernel_closed hp hc) hf twice hx,swap]

#print axioms invariant_kernel_character

end Rule30BinaryTower
