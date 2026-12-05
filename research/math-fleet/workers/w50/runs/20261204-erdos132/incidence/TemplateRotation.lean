import RotationExceptions
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Basic

namespace Erdos132.TemplateRotation

open Finset
open scoped Classical

noncomputable def lengths (A B : Finset ℂ) : Finset ℝ :=
  insert 0 (((A ×ˢ A).image (fun q => ‖q.1-q.2‖)) ∪
            ((B ×ˢ B).image (fun q => ‖q.1-q.2‖)))

structure Good (A B : Finset ℂ) (u : ℂ) : Prop where
  separate : ∀ a ∈ A, ∀ b ∈ B, ∀ d ∈ lengths A B, ‖a-u*b‖ ≠ d
  left : ∀ a ∈ A, ∀ b ∈ B, ∀ e ∈ B, ‖a-u*b‖ = ‖a-u*e‖ → b=e
  right : ∀ b ∈ B, ∀ a ∈ A, ∀ e ∈ A, ‖a-u*b‖ = ‖e-u*b‖ → a=e

noncomputable def eventBudget (A B : Finset ℂ) (extra : Finset ℝ) : ℕ :=
  2 * (A.card*B.card*(lengths A B ∪ extra).card + A.card*B.offDiag.card + B.card*A.offDiag.card)

private theorem collect {α : Type*} (I : Finset α) (event : α → Set ℂ)
    (covers : ∀ i ∈ I, ∃ F : Finset ℂ, F.card ≤ 2 ∧ event i ⊆ (F : Set ℂ)) :
    ∃ E : Finset ℂ, E.card ≤ I.card*2 ∧ ∀ i ∈ I, ∀ u ∈ event i, u ∈ E := by
  classical
  let f (i : I) : Finset ℂ := (covers i.val i.property).choose
  refine ⟨I.attach.biUnion f,?_,?_⟩
  · have bound := card_biUnion_le_card_mul I.attach f 2 (fun i _ => (covers i.val i.property).choose_spec.1)
    simpa using bound
  · intro i hi u hu
    apply mem_biUnion.mpr
    exact ⟨⟨i,hi⟩,mem_attach _ _,(covers i hi).choose_spec.2 hu⟩

/-- For two fixed, completely arbitrary finite planar point sets avoiding the
rotation center, all angles outside a finite exceptional set give a proper
edge colouring on their cross pairs and separate those colours from both
internal distance sets. -/
theorem good_outside_ext (A B : Finset ℂ) (extra : Finset ℝ) (ha : ∀ a ∈ A, a ≠ 0) (hb : ∀ b ∈ B, b ≠ 0) :
    ∃ E : Finset ℂ, E.card ≤ eventBudget A B extra ∧ ∀ u : ℂ, ‖u‖=1 → u∉E →
      Good A B u ∧ ∀ a ∈ A, ∀ b ∈ B, ∀ d ∈ extra, ‖a-u*b‖ ≠ d := by
  classical
  let L := lengths A B ∪ extra
  let I := (A ×ˢ B) ×ˢ L
  let J := A ×ˢ B.offDiag
  let K := B ×ˢ A.offDiag
  let F (q : (ℂ × ℂ) × ℝ) := {u : ℂ | ‖u‖=1 ∧ ‖q.1.1-u*q.1.2‖=q.2}
  let G (q : ℂ × (ℂ × ℂ)) := {u : ℂ | ‖u‖=1 ∧ ‖q.1-u*q.2.1‖=‖q.1-u*q.2.2‖}
  let H (q : ℂ × (ℂ × ℂ)) := {u : ℂ | ‖u‖=1 ∧ ‖q.2.1-u*q.1‖=‖q.2.2-u*q.1‖}
  have finiteF (q) (hq : q∈I) : ∃ W : Finset ℂ, W.card ≤ 2 ∧ F q ⊆ (W : Set ℂ) := by
    have h := mem_product.mp (mem_product.mp hq).1
    exact RotationExceptions.fixed_length_cover (ha _ h.1) (hb _ h.2) q.2
  have finiteG (q) (hq : q∈J) : ∃ W : Finset ℂ, W.card ≤ 2 ∧ G q ⊆ (W : Set ℂ) := by
    obtain ⟨a,off⟩ := mem_product.mp hq
    exact RotationExceptions.fixed_left_cover (ha _ a) (mem_offDiag.mp off).2.2
  have finiteH (q) (hq : q∈K) : ∃ W : Finset ℂ, W.card ≤ 2 ∧ H q ⊆ (W : Set ℂ) := by
    obtain ⟨b,off⟩ := mem_product.mp hq
    exact RotationExceptions.fixed_right_cover (hb _ b) (mem_offDiag.mp off).2.2
  obtain ⟨E,bE,coverE⟩ := collect I F finiteF
  obtain ⟨S,bS,coverS⟩ := collect J G finiteG
  obtain ⟨T,bT,coverT⟩ := collect K H finiteH
  refine ⟨E ∪ (S ∪ T),?_,?_⟩
  · have unionE := card_union_le E (S∪T)
    have unionS := card_union_le S T
    simp only [I,J,K,L,card_product] at bE bS bT
    unfold eventBudget
    omega
  intro u unit excluded
  have no (a : ℂ) (aA : a∈A) (b : ℂ) (bB : b∈B) (d : ℝ) (dL : d∈L)
      (equal : ‖a-u*b‖=d) : False :=
    excluded (mem_union_left _ (coverE ((a,b),d)
      (mem_product.mpr ⟨mem_product.mpr ⟨aA,bB⟩,dL⟩) u ⟨unit,equal⟩))
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact fun a aA b bB d hd => no a aA b bB d (mem_union_left _ hd)
  · intro a aA b bB e eB equal
    by_contra ne
    exact excluded (mem_union_right _ (mem_union_left _ (coverS (a,b,e)
      (mem_product.mpr ⟨aA,mem_offDiag.mpr ⟨bB,eB,ne⟩⟩) u ⟨unit,equal⟩)))
  · intro b bB a aA e eA equal
    by_contra ne
    exact excluded (mem_union_right _ (mem_union_right _ (coverT (b,a,e)
      (mem_product.mpr ⟨bB,mem_offDiag.mpr ⟨aA,eA,ne⟩⟩) u ⟨unit,equal⟩)))

  · exact fun a aA b bB d hd => no a aA b bB d (mem_union_right _ hd)

theorem good_outside (A B : Finset ℂ) (ha : ∀ a ∈ A, a ≠ 0) (hb : ∀ b ∈ B, b ≠ 0) :
    ∃ E : Finset ℂ, ∀ u : ℂ, ‖u‖=1 → u∉E → Good A B u := by
  obtain ⟨E,_,ok⟩ := good_outside_ext A B ∅ ha hb
  exact ⟨E,fun u unit outside => (ok u unit outside).1⟩

end Erdos132.TemplateRotation
#print axioms Erdos132.TemplateRotation.good_outside_ext
#print axioms Erdos132.TemplateRotation.good_outside
