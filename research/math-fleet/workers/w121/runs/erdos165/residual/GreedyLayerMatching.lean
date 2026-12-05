import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos165.GreedyLayerMatching

variable {V : Type*} [DecidableEq V]

def Independent (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ E u v

structure CoveringMatching (E : V → V → Prop) (B A : Finset V) where
  toFun : ↥B → ↥A
  injective : Function.Injective toFun
  edge : ∀ (x : ↥B), E (x : V) (toFun x : V)

/-- Hall's theorem within an induced residual vertex set. Every independent
set disjoint from a maximum set in that residual admits a covering matching
into the maximum set. -/
theorem residual_cover (E : V → V → Prop) {W A B : Finset V}
    (symm : ∀ u v, E u v → E v u)
    (hA : A ⊆ W) (hB : B ⊆ W) (hAB : Disjoint A B)
    (hiA : Independent E A) (hiB : Independent E B)
    (hmax : ∀ J ⊆ W, Independent E J → J.card ≤ A.card) :
    Nonempty (CoveringMatching E B A) := by
  classical
  let family : ↥B → Finset V := fun x => A.filter (fun v => E (x : V) v)
  have hall : ∀ F : Finset ↥B, F.card ≤ (F.biUnion family).card := by
    intro F
    let X : Finset V := F.image (fun x : ↥B => (x : V))
    let P : Finset V := F.biUnion family
    have hX : X ⊆ B := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.property
    have hP : P ⊆ A := by
      intro u hu
      obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hu
      exact (Finset.mem_filter.mp hx).1
    have cross : ∀ x ∈ X, ∀ u ∈ A \ P, ¬ E x u := by
      intro x hx u hu hxu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hu' := Finset.mem_sdiff.mp hu
      exact hu'.2 (Finset.mem_biUnion.mpr
        ⟨y, hy, Finset.mem_filter.mpr ⟨hu'.1, hxu⟩⟩)
    have hind : Independent E ((A \ P) ∪ X) := by
      intro u hu v hv
      rcases Finset.mem_union.mp hu with hu | hu <;>
        rcases Finset.mem_union.mp hv with hv | hv
      · exact hiA u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1
      · intro huv
        exact cross v hv u hu (symm u v huv)
      · exact cross u hu v hv
      · exact hiB u (hX hu) v (hX hv)
    have hsub : (A \ P) ∪ X ⊆ W :=
      Finset.union_subset (Finset.sdiff_subset.trans hA) (hX.trans hB)
    have hdisj : Disjoint (A \ P) X := by
      rw [Finset.disjoint_left]
      intro u hu hx
      exact Finset.disjoint_left.mp hAB (Finset.mem_sdiff.mp hu).1 (hX hx)
    have hb := hmax _ hsub hind
    rw [Finset.card_union_of_disjoint hdisj] at hb
    have hp := Finset.card_sdiff_add_card_eq_card hP
    have hx : X.card = F.card := by
      dsimp [X]
      exact Finset.card_image_of_injective F Subtype.coe_injective
    change F.card ≤ P.card
    omega
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective family).mp hall
  refine ⟨⟨fun x => ⟨f x, (Finset.mem_filter.mp (hm x)).1⟩, ?_, ?_⟩⟩
  · intro x y he
    exact hf (congrArg (fun z : ↥A => (z : V)) he)
  · intro x
    exact (Finset.mem_filter.mp (hm x)).2

/-- Pairwise covering matchings for three successive greedy independent layers.
A triangle-free graph forbids coincidence between the directly assigned
reference slot and the slot obtained by following the outside matching. -/
theorem greedy_triple (E : V → V → Prop) {W A B C : Finset V}
    (symm : ∀ u v, E u v → E v u)
    (triangle : ∀ u v w, E u v → E v w → E w u → False)
    (hA : A ⊆ W) (hB : B ⊆ W \ A) (hC : C ⊆ W \ (A ∪ B))
    (hiA : Independent E A) (hiB : Independent E B) (hiC : Independent E C)
    (hmaxA : ∀ J ⊆ W, Independent E J → J.card ≤ A.card)
    (hmaxB : ∀ J ⊆ W \ A, Independent E J → J.card ≤ B.card) :
    ∃ (f : CoveringMatching E B A) (g : CoveringMatching E C A)
      (h : CoveringMatching E C B), ∀ (x : ↥C), f.toFun (h.toFun x) ≠ g.toFun x := by
  classical
  have hBW : B ⊆ W := hB.trans Finset.sdiff_subset
  have hCW : C ⊆ W := hC.trans Finset.sdiff_subset
  have hCA : C ⊆ W \ A := by
    intro x hx
    have hh := Finset.mem_sdiff.mp (hC hx)
    exact Finset.mem_sdiff.mpr ⟨hh.1, fun hxa => hh.2 (Finset.mem_union.mpr (Or.inl hxa))⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hxb
    exact (Finset.mem_sdiff.mp (hB hxb)).2 hx
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro x hx hxc
    exact (Finset.mem_sdiff.mp (hCA hxc)).2 hx
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hx hxc
    exact (Finset.mem_sdiff.mp (hC hxc)).2 (Finset.mem_union.mpr (Or.inr hx))
  obtain ⟨f⟩ := residual_cover E symm hA hBW hAB hiA hiB hmaxA
  obtain ⟨g⟩ := residual_cover E symm hA hCW hAC hiA hiC hmaxA
  obtain ⟨h⟩ := residual_cover E symm hB hCA hBC hiB hiC hmaxB
  refine ⟨f, g, h, ?_⟩
  intro x he
  have he' : (f.toFun (h.toFun x) : V) = (g.toFun x : V) :=
    congrArg (fun z : ↥A => (z : V)) he
  have h1 := h.edge x
  have h2 := f.edge (h.toFun x)
  have h3 := g.edge x
  rw [he'] at h2
  exact triangle _ _ _ h1 h2 (symm _ _ h3)

def slots {E : V → V → Prop} {B A : Finset V}
    (f : CoveringMatching E B A) : Finset V :=
  Finset.univ.image (fun x : ↥B => (f.toFun x : V))

theorem slots_subset {E : V → V → Prop} {B A : Finset V}
    (f : CoveringMatching E B A) : slots f ⊆ A := by
  classical
  intro u hu
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
  exact (f.toFun x).property

theorem slots_card {E : V → V → Prop} {B A : Finset V}
    (f : CoveringMatching E B A) : (slots f).card = B.card := by
  classical
  have hinj : Function.Injective (fun x : ↥B => (f.toFun x : V)) := by
    intro x y he
    exact f.injective (Subtype.ext he)
  unfold slots
  rw [Finset.card_image_of_injective _ hinj]
  simp

/-- At least |B|+|C|-|A| slot collisions, even for arbitrary choices
of the two covering matchings into A. -/
theorem common_slots {E : V → V → Prop} {A B C : Finset V}
    (f : CoveringMatching E B A) (g : CoveringMatching E C A) :
    B.card + C.card ≤ A.card + (slots f ∩ slots g).card := by
  classical
  have hb := slots_card f
  have hc := slots_card g
  have hu := Finset.card_le_card (Finset.union_subset (slots_subset f) (slots_subset g))
  have hsum := Finset.card_union_add_card_inter (slots f) (slots g)
  omega

end Erdos165.GreedyLayerMatching

#print axioms Erdos165.GreedyLayerMatching.residual_cover
#print axioms Erdos165.GreedyLayerMatching.greedy_triple
#print axioms Erdos165.GreedyLayerMatching.common_slots
