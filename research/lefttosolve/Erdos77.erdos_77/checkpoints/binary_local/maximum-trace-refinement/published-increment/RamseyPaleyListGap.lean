import RamseyPaleyEveryHash
import RamseyPaleyMaskCount

namespace Erdos77PaleyListGap

open Erdos77PaleyBase Erdos77PaleyQuotient Erdos77PaleyAllMasks Erdos77PaleyMaskArithmetic
open Erdos77PaleyMaskCount Erdos77PaleyPerfectHash Erdos77PaleyRimLists Erdos77PaleyPatternUnion

/-- At every length, the original twelve-vertex system has a true list-four code
of size at least (4241/1000)^s / 5. Every word is distinct and lies in the
prescribed actual outsider alphabet; every product of the ten rows has load ≤ 4. -/
theorem actual_all_lengths (s : ℕ) :
    ∃ W : Fin (mass pay s 0) → Fin s → ℕ, Function.Injective W ∧
      (∀ x i, W x i∈outside) ∧
      (∀ I : Fin s → Fin 10, ∀ f : Fin 5 → _, Function.Injective f →
        ¬ (∀ a i, old (I i) (W (f a) i))) ∧
      4241^s ≤ 5*(mass pay s 0)*1000^s := by
  classical
  let H := fun n => Classical.choose (at_every_length n)
  have spec (n) := Classical.choose_spec (at_every_length n)
  obtain ⟨W,inj,outs,cap⟩ := all_masks (fun p : Pattern s => hashRows (pairs p))
    (fun p => H (pairs p)) (fun p => (spec (pairs p)).1) (fun p => (spec (pairs p)).2)
  let e : Fin (mass pay s 0) ≃ Messages s :=
    (finCongr (count_all s).symm).trans (Fintype.equivFin (Messages s)).symm
  refine ⟨fun x => W (e x),inj.comp e.injective,fun x => outs (e x),?_,rate s⟩
  intro I f hf box
  exact cap I (fun a => e (f a)) (e.injective.comp hf) box

end Erdos77PaleyListGap
#print axioms Erdos77PaleyListGap.actual_all_lengths
