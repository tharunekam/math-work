import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos165.NearExchange

variable {V : Type*} [DecidableEq V]

def Independent (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ E u v

/-- Every independent set admits a matching of its vertices outside a maximum
independent set into the vertices it removes. Triangle-freeness is not needed. -/
theorem exchange_injection (E : V → V → Prop) {S I : Finset V}
    (symm : ∀ u v, E u v → E v u)
    (hS : Independent E S) (hI : Independent E I)
    (hmax : ∀ J : Finset V, Independent E J → J.card ≤ S.card) :
    ∃ f : ↥(I \ S) → V, Function.Injective f ∧
      ∀ x, f x ∈ S \ I ∧ E (x : V) (f x) := by
  classical
  let family : ↥(I \ S) → Finset V := fun x => S.filter (fun v => E (x : V) v)
  have hall : ∀ A : Finset ↥(I \ S), A.card ≤ (A.biUnion family).card := by
    intro A
    let T : Finset V := A.image (fun x : ↥(I \ S) => (x : V))
    let P : Finset V := A.biUnion family
    have hT : T ⊆ I \ S := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.property
    have hP : P ⊆ S := by
      intro s hs
      obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hs
      exact (Finset.mem_filter.mp hx).1
    have cross : ∀ x ∈ T, ∀ s ∈ S \ P, ¬ E x s := by
      intro x hx s hs hxs
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hs' := Finset.mem_sdiff.mp hs
      exact hs'.2 (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hs'.1, hxs⟩⟩)
    have hJ : Independent E ((S \ P) ∪ T) := by
      intro u hu v hv
      rcases Finset.mem_union.mp hu with hu | hu <;>
        rcases Finset.mem_union.mp hv with hv | hv
      · exact hS u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1
      · intro huv
        exact cross v hv u hu (symm u v huv)
      · exact cross u hu v hv
      · exact hI u (Finset.mem_sdiff.mp (hT hu)).1 v (Finset.mem_sdiff.mp (hT hv)).1
    have hdisj : Disjoint (S \ P) T := by
      rw [Finset.disjoint_left]
      intro u hu ht
      exact (Finset.mem_sdiff.mp (hT ht)).2 (Finset.mem_sdiff.mp hu).1
    have hbound := hmax _ hJ
    rw [Finset.card_union_of_disjoint hdisj] at hbound
    have hp := Finset.card_sdiff_add_card_eq_card hP
    have ht : T.card = A.card := by
      dsimp [T]
      exact Finset.card_image_of_injective A Subtype.coe_injective
    change A.card ≤ P.card
    omega
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective family).mp hall
  refine ⟨f, hf, ?_⟩
  intro x
  have hx := Finset.mem_filter.mp (hmem x)
  refine ⟨Finset.mem_sdiff.mpr ⟨hx.1, ?_⟩, hx.2⟩
  intro hfi
  exact hI (x : V) (Finset.mem_sdiff.mp x.property).1 (f x) hfi hx.2

/-- At most r vertices of S outside a near-maximum set can be unmatched. -/
theorem deficit_card {S I T M : Finset V} {r : ℕ}
    (hT : T ⊆ S \ I) (hM : M ⊆ S \ I)
    (hmatch : M.card = (I \ S).card) (hnear : S.card ≤ I.card + r) :
    T.card ≤ (T ∩ M).card + r := by
  have hUnion : T ∪ M ⊆ S \ I := Finset.union_subset hT hM
  have hsub := Finset.card_le_card hUnion
  have htm := Finset.card_union_add_card_inter T M
  have hs := Finset.card_sdiff_add_card_inter S I
  have hi := Finset.card_sdiff_add_card_inter I S
  rw [Finset.inter_comm I S] at hi
  omega

/-- An edge u--x is active if it occurs in a matching for some independent set
of size at least |S|-r. The orientation is from S to its complement. -/
def NearActive (E : V → V → Prop) (S : Finset V) (r : ℕ) (u x : V) : Prop :=
  ∃ I : Finset V, Independent E I ∧ S.card ≤ I.card + r ∧
    ∃ f : ↥(I \ S) → V, Function.Injective f ∧
      (∀ y, f y ∈ S \ I ∧ E (y : V) (f y)) ∧
      ∃ y : ↥(I \ S), (y : V) = x ∧ f y = u

/-- A set closed under active exchange edges and containing more than r vertices
of S intersects every independent set of size at least |S|-r. In particular,
this applies to any union of connected components of the exchange graph. -/
theorem near_independent_meets_closed (E : V → V → Prop) {S I C : Finset V} {r : ℕ}
    (symm : ∀ u v, E u v → E v u)
    (hS : Independent E S) (hI : Independent E I)
    (hmax : ∀ J : Finset V, Independent E J → J.card ≤ S.card)
    (hnear : S.card ≤ I.card + r)
    (hclosed : ∀ u x, NearActive E S r u x → (u ∈ C ↔ x ∈ C))
    (hlarge : r < (S ∩ C).card) : ¬ Disjoint I C := by
  classical
  intro hd
  obtain ⟨f, hf, hmap⟩ := exchange_injection E symm hS hI hmax
  let M : Finset V := Finset.univ.image f
  have hM : M ⊆ S \ I := by
    intro u hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    exact (hmap x).1
  have hMcard : M.card = (I \ S).card := by
    dsimp [M]
    rw [Finset.card_image_of_injective _ hf]
    exact Finset.card_attach _
  have hT : S ∩ C ⊆ S \ I := by
    intro u hu
    obtain ⟨hus, huc⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_sdiff.mpr ⟨hus, fun hui => Finset.disjoint_left.mp hd hui huc⟩
  have hTM : Disjoint (S ∩ C) M := by
    rw [Finset.disjoint_left]
    intro u hu hm
    obtain ⟨x, _, hxu⟩ := Finset.mem_image.mp hm
    have ha : NearActive E S r u (x : V) :=
      ⟨I, hI, hnear, f, hf, hmap, x, rfl, hxu⟩
    have hxc := (hclosed u (x : V) ha).mp (Finset.mem_inter.mp hu).2
    exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mp x.property).1 hxc
  have hc := deficit_card hT hM hMcard hnear
  rw [Finset.disjoint_iff_inter_eq_empty.mp hTM] at hc
  simp at hc
  omega

end Erdos165.NearExchange

#print axioms Erdos165.NearExchange.exchange_injection
#print axioms Erdos165.NearExchange.deficit_card
#print axioms Erdos165.NearExchange.near_independent_meets_closed
