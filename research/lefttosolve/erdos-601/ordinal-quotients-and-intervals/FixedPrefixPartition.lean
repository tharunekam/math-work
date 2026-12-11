import ForestPrefixCode
import ForestAntichainPartition

/-! # Ordinal partitions in the tree of finite words -/

namespace OrdinalRay

open Ordinal Erdos601 SimpleGraph Set

/-- Pull the reversed prefix order of finite words back to any injectively
labelled collection of vertices. Its upper cone consists of prefixes of
one word, hence has at most one member of each admissible length. -/
def prefixForestOn {V W : Type} (e : V ↪ List W) : FiniteAncestorOrder V where
  le x y := (e y).IsPrefix (e x)
  lt x y := (e y).IsPrefix (e x) ∧ ¬ (e x).IsPrefix (e y)
  le_refl x := List.prefix_refl _
  le_trans _ _ _ xy yz := yz.trans xy
  le_antisymm x y xy yx := e.injective (yx.eq_of_length_le xy.length_le)
  upper_chain _ _ _ xy xz := (List.prefix_or_prefix_of_prefix xy xz).symm
  upper_finite := by
    intro x
    let S := {y : V | (e y).IsPrefix (e x)}
    let size (y : S) : Fin ((e x).length+1) := ⟨(e y.val).length,Nat.lt_succ_of_le y.property.length_le⟩
    have inj : Function.Injective size := by
      intro a b eq
      have len : (e a.val).length = (e b.val).length := congrArg Fin.val eq
      exact Subtype.ext (e.injective ((List.prefix_of_prefix_length_le a.property b.property len.le).eq_of_length len))
    have : Finite S := Finite.of_injective size inj
    exact Set.finite_coe_iff.mp this

/-- On the single tree of finite words, a labelled ground set has a
countably infinite chain if some injective sequence of its vertices
has pairwise prefix-comparable labels. -/
def HasPrefixChain {V W : Type} (e : V → List W) : Prop :=
  ∃ g : ℕ → V, Function.Injective g ∧ ∀ i j, i < j →
    (e (g i)).IsPrefix (e (g j)) ∨ (e (g j)).IsPrefix (e (g i))

/-- Every graph and every auxiliary forest order can be replaced by an
injection into the same fixed prefix tree, for arbitrary ordinal targets. -/
theorem ordinal_partition_iff_fixed_prefix_tree {V : Type} [LinearOrder V] [WellFoundedLT V]
    (β : Ordinal.{0}) :
    (∀ G : SimpleGraph V, HasRay G ∨ β ∈ independentSpectrum G) ↔
    ∀ e : V ↪ List (Option V), ¬ HasPrefixChain e →
      ∃ S : Set V, IsAntichain (fun x y => (e x).IsPrefix (e y)) S ∧ typeLT S = β := by
  classical
  rw [ordinal_ray_partition_iff_forest_antichain]
  constructor
  · intro all e no
    rcases all (prefixForestOn e) with ⟨g,inj,chain⟩ | ⟨S,anti,eq⟩
    · exact (no ⟨g,inj,fun i j lt => (chain i j lt).symm⟩).elim
    · exact ⟨S,fun x hx y hy diff => anti hy hx diff.symm,eq⟩
  · intro all t
    by_cases has : t.hasInfiniteChain
    · exact Or.inl has
    · obtain ⟨e,law⟩ := t.embeds_in_prefix_tree
      have no : ¬ HasPrefixChain e := by
        rintro ⟨g,inj,chain⟩
        apply has
        refine ⟨g,inj,fun i j lt => ?_⟩
        exact (chain i j lt).elim (fun f => Or.inr ((law _ _).mp f)) (fun b => Or.inl ((law _ _).mp b))
      obtain ⟨S,anti,eq⟩ := all e no
      refine Or.inr ⟨S,?_,eq⟩
      intro x hx y hy diff xy
      exact anti hy hx diff.symm ((law x y).mpr xy)

theorem erdos601_iff_fixed_prefix_tree (α : Ordinal.{0}) :
    HasPathOrIndepSetOfType α ↔
    ∀ e : α.ToType ↪ List (Option α.ToType), ¬ HasPrefixChain e →
      ∃ S : Set α.ToType, IsAntichain (fun x y => (e x).IsPrefix (e y)) S ∧ typeLT S = α :=
  ordinal_partition_iff_fixed_prefix_tree α

end OrdinalRay

#print axioms OrdinalRay.prefixForestOn
#print axioms OrdinalRay.ordinal_partition_iff_fixed_prefix_tree
#print axioms OrdinalRay.erdos601_iff_fixed_prefix_tree
