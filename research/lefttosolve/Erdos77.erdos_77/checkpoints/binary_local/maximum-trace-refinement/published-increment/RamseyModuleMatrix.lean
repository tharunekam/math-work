import RamseyModuleReplacement
import Mathlib.Data.Fintype.BigOperators

namespace Erdos77Shell

open Finset SimpleGraph

/-- The first class is blue, the second is red, and F gives the cross
red edges. The two classes may have different finite sizes. -/
def shell {A B : Type*} (F : A → B → Prop) : SimpleGraph (A⊕B) where
  Adj
    | .inl _,.inl _ => False
    | .inr b,.inr c => b≠c
    | .inl a,.inr b | .inr b,.inl a => F a b
  symm.symm
    | .inl _,.inl _ => id
    | .inr _,.inr _ => Ne.symm
    | .inl _,.inr _ | .inr _,.inl _ => id
  loopless.irrefl
    | .inl _ => id
    | .inr _ => fun h => h rfl

theorem shell_red_iff {A B : Type*} [Fintype A] [Fintype B] (F : A → B → Prop) :
    (shell F).CliqueFree (Fintype.card B+1) ↔ ∀ a,∃ b,¬F a b := by
  classical
  constructor
  · intro free a
    by_contra! all
    let S : Finset (A⊕B) := ({a} : Finset A).disjSum (univ : Finset B)
    have cl : (shell F).IsClique (S : Set (A⊕B)) := by
      rintro (x|x) hx (y|y) hy ne
      · have ex : x=a := Finset.mem_singleton.mp (Finset.inl_mem_disjSum.mp hx)
        have ey : y=a := Finset.mem_singleton.mp (Finset.inl_mem_disjSum.mp hy)
        exact ne (congrArg Sum.inl (ex.trans ey.symm))
      · have ex : x=a := Finset.mem_singleton.mp (Finset.inl_mem_disjSum.mp hx)
        subst x
        exact all y
      · have ey : y=a := Finset.mem_singleton.mp (Finset.inl_mem_disjSum.mp hy)
        subst y
        exact all x
      · exact fun eq => ne (congrArg Sum.inr eq)
    have card : S.card=Fintype.card B+1 := by simp [S,add_comm]
    exact free S ⟨cl,card⟩
  · intro allowed
    choose pick avoid using allowed
    let color : A⊕B → B := Sum.elim pick id
    have proper {u v : A⊕B} (edge : (shell F).Adj u v) : color u≠color v := by
      cases u with
      | inl a =>
        cases v with
        | inl a' => exact False.elim edge
        | inr b =>
          intro eq
          change pick a=b at eq
          exact avoid a (eq.symm ▸ edge)
      | inr b =>
        cases v with
        | inl a =>
          intro eq
          change b=pick a at eq
          exact avoid a (eq ▸ edge)
        | inr b' => exact edge
    intro C hit
    let map : C → B := fun v => color v.val
    have inj : Function.Injective map := by
      intro u v eq
      apply Subtype.ext
      by_contra ne
      exact proper (hit.isClique u.property v.property ne) eq
    have count := Fintype.card_le_of_injective map inj
    have num : C.card≤Fintype.card B := by simpa using count
    have size := hit.card_eq
    omega

private def swapIso {A B : Type*} (F : A → B → Prop) :
    (shell F)ᶜ ≃g shell (fun b a => ¬ F a b) where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by
    rintro (a|a) (b|b) <;> simp [shell,SimpleGraph.compl_adj]

theorem shell_blue_iff {A B : Type*} [Fintype A] [Fintype B] (F : A → B → Prop) :
    (shell F)ᶜ.CliqueFree (Fintype.card A+1) ↔ ∀ b,∃ a,F a b := by
  classical
  let iso := swapIso F
  have flip : (shell F)ᶜ.CliqueFree (Fintype.card A+1) ↔
      (shell (fun b a => ¬F a b)).CliqueFree (Fintype.card A+1) :=
    ⟨fun h => SimpleGraph.CliqueFree.comap iso.symm.toEmbedding.isContained h,
      fun h => SimpleGraph.CliqueFree.comap iso.toEmbedding.isContained h⟩
  simpa using flip.trans (shell_red_iff (fun b a => ¬F a b))

/-- Characterize every saturated outside matrix: no all-red row and
no all-blue column, with the two ambient colour caps kept distinct. -/
theorem shell_avoids_iff {A B : Type*} [Fintype A] [Fintype B] (F : A → B → Prop) :
    (shell F).CliqueFree (Fintype.card B+1) ∧ (shell F)ᶜ.CliqueFree (Fintype.card A+1) ↔
    (∀ a,∃ b,¬F a b) ∧ (∀ b,∃ a,F a b) := and_congr (shell_red_iff F) (shell_blue_iff F)

end Erdos77Shell

#print axioms Erdos77Shell.shell_red_iff
#print axioms Erdos77Shell.shell_blue_iff
#print axioms Erdos77Shell.shell_avoids_iff
