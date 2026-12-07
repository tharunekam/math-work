import ElevenPhysicalInputs
import FieldCatalogueEmbedding

namespace Erdos132.ElevenMaximalRoot
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldTables (ElevenCoreContext)
open Erdos132.FieldTables.CatalogueWord (Listed word GlobalRootExcluded eliminate_embedding)
open Erdos132.Coverage (packed)
open Erdos132.Coverage.Catalogue (Id codes)
open Erdos132.PatternRestriction (Colouring Realizable Embedding)
open OMA.S_erdos_132 (rareDistances)

abbrev ClassifiedAt (n : Nat) : Prop :=
  ∀ d : Colouring n 4, Realizable d → ∃ j : Id, Listed n j ∧ Nonempty (Embedding (packed n (codes j)) d)

/-- A putative counterexample supplies a genuine four-colour core. A physical
classification by embeddings and exclusion on the corresponding canonical
words suffice, even when a word exclusion requires maximum cardinality. -/
theorem two_rare_of_root_exclusions
    (classes : ∀ n, 6≤n → n≤9 → ClassifiedAt n)
    (exclusions : ∀ n j, Listed n j → GlobalRootExcluded n (word n j))
    (A : Finset Plane) (size : A.card=11) : 2≤(rareDistances A).card := by
  classical
  by_contra! small
  obtain ⟨n,x,R,lo,hi,context,largest,short⟩ := physical_inputs A size (by omega)
  let d : Colouring n 4 := fun i j => if h : i<j then Classical.choose (short i j h) else 0
  have measured (i j : Fin n) (lt : i<j) : dist (x i.val) (x j.val)=R (d i j).val := by
    simpa only [d,dif_pos lt] using Classical.choose_spec (short i j lt)
  have real : Realizable d := by
    refine ⟨fun i => x i.val,fun k => (R k.val)^2,?_,context.square_injective,?_⟩
    · intro i j eq
      apply Fin.ext
      by_contra ne
      exact context.distinct i.val i.isLt j.val j.isLt ne eq
    · intro i j lt
      exact congrArg (fun a : ℝ => a^2) (measured i j lt)
  obtain ⟨j,listed,⟨e⟩⟩ := classes n lo hi d real
  exact eliminate_embedding context largest d measured listed e (exclusions n j listed)

end Erdos132.ElevenMaximalRoot
#print axioms Erdos132.ElevenMaximalRoot.two_rare_of_root_exclusions
