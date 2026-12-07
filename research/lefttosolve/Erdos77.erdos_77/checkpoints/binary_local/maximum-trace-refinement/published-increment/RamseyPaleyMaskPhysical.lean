prelude
import RamseyPaleyEnumeration
import RamseyPaleyShortHashes
import RamseyPaleyStrictListGap

namespace Erdos77PaleyMaskPhysical

open Erdos77PaleyBase Erdos77PaleyQuotient Erdos77PaleyAllMasks Erdos77PaleyMaskArithmetic
open Erdos77PaleyCompression Erdos77PaleyPerfectHash Erdos77PaleyRimLists Erdos77PaleyPatternUnion
open Erdos77PaleyEnumeration Erdos77PaleyShortHashes Erdos77PaleyStrictListGap

/-- An ordinary code uses the actual outsider alphabet and separates every
two active words by a genuine pair of incompatible symbols. -/
def Ordinary (s n : Nat) (V : Nat → Nat → Nat) : Prop :=
  (∀ a, a<n → ∀ j, j<s → V a j∈outside) ∧
    ∀ a, a<n → ∀ b, b<n → a≠b → ∃ j, j<s ∧ hit (V a j) (V b j)=false

/-- A four-list witness code of prescribed size, with the quantitative advantage
over every ordinary code measured on the very same ten rows and twelve vertices. -/
def PhysicalGap (s : Nat) : Prop :=
  ∃ W : Fin (mass pay s 0) → Fin s → Nat,
    Function.Injective W ∧ (∀ a j, W a j∈outside) ∧
    (∀ I : Fin s → Fin 10, ∀ f : Fin 5 → _, Function.Injective f →
      ¬ (∀ a i, old (I i) (W (f a) i))) ∧
    4241^s ≤ 5*(mass pay s 0)*1000^s ∧
    ∀ n V, Ordinary s n V →
      n*4241000^s ≤ 5*(mass pay s 0)*4236068^s ∧ (1384≤s → n<mass pay s 0)

/-- Composes the finite first-moment input, the explicit message enumeration,
all actual row products and the universal ordinary-code upper certificate. -/
theorem of_first_moment
    (existence : ∀ m n : Nat, m^5*601^n<625^n →
      ∃ H : Fin m → Fin n → Fin 5, FivePerfect H) (s : Nat) : PhysicalGap s := by
  let H := fun t => Classical.choose (all_of_first_moment existence t)
  have hH (t) := Classical.choose_spec (all_of_first_moment existence t)
  obtain ⟨E,inj,outs,cap⟩ := all_masks (fun p : Pattern s => hashRows (pairs p))
    (fun p => H (pairs p)) (fun p => (hH (pairs p)).1) (fun p => (hH (pairs p)).2)
  obtain ⟨lookup,distinct⟩ := indexed_inputs s
  refine ⟨fun x => E (lookup x),inj.comp distinct,fun x => outs (lookup x),?_,rate s,?_⟩
  · intro I f hf box
    exact cap I (fun x => lookup (f x)) (distinct.comp hf) box
  · intro n V h
    exact ⟨exponential_advantage s n V h.1 h.2,fun hs => ordinary_smaller s n hs V h.1 h.2⟩

end Erdos77PaleyMaskPhysical
#print axioms Erdos77PaleyMaskPhysical.of_first_moment
