import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

namespace FleetHelpers.UniformForks
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def out (r : V → V → Bool) (i : V) : Finset V := univ.filter (fun j => r i j = true)

def forks (r : V → V → Bool) : Finset (Σ _ : V, Finset V) :=
  univ.sigma fun i => (out r i).powersetCard 2

def vertices (p : Σ _ : V, Finset V) := insert p.1 p.2

/-- In an orientation, the central vertex of a two-edge outgoing fork is
unique on its three-element support. -/
theorem unique (r : V → V → Bool)
    (asymm : ∀ i j, r i j = true → r j i ≠ true) :
    Set.InjOn vertices (forks r : Set (Σ _ : V, Finset V)) := by
  intro p hp q hq eqv
  rcases p with ⟨i,s⟩
  rcases q with ⟨j,t⟩
  have hs := (mem_powersetCard.mp (mem_sigma.mp hp).2).1
  have ht := (mem_powersetCard.mp (mem_sigma.mp hq).2).1
  change insert i s = insert j t at eqv
  have same : i = j := by
    by_contra ne
    have js : j ∈ insert i s := eqv.symm ▸ mem_insert_self j t
    have it : i ∈ insert j t := eqv ▸ mem_insert_self i s
    have hij := (mem_filter.mp (hs ((mem_insert.mp js).resolve_left (Ne.symm ne)))).2
    have hji := (mem_filter.mp (ht ((mem_insert.mp it).resolve_left ne))).2
    exact asymm i j hij hji
  subst j
  have h₁ : i ∉ s := fun hi => (fun z => asymm i i z z) (mem_filter.mp (hs hi)).2
  have h₂ : i ∉ t := fun hi => (fun z => asymm i i z z) (mem_filter.mp (ht hi)).2
  have u := congrArg (fun v : Finset V => v.erase i) eqv
  have v : s=t := by simpa [h₁,h₂] using u
  cases v
  rfl

/-- Count distinct triples and their forbidden outgoing forks. -/
theorem count (r : V → V → Bool) (H : Finset (Finset V))
    (asymm : ∀ i j, r i j = true → r j i ≠ true)
    (uniform : ∀ s ∈ H, s.card = 3)
    (blocked : ∀ p ∈ forks r, vertices p ∉ H) :
    H.card + (∑ i, ((out r i).card).choose 2) ≤ (Fintype.card V).choose 3 := by
  have disj : Disjoint H ((forks r).image vertices) := by
    apply disjoint_left.mpr
    intro s hs him
    obtain ⟨p,hp,rfl⟩ := mem_image.mp him
    exact blocked p hp hs
  have covered : H ∪ (forks r).image vertices ⊆ (univ : Finset V).powersetCard 3 := by
    intro s hs
    rcases mem_union.mp hs with hs|hs
    · exact mem_powersetCard.mpr ⟨subset_univ _,uniform s hs⟩
    obtain ⟨⟨i,t⟩,hp,rfl⟩ := mem_image.mp hs
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_sigma.mp hp).2
    have hn : i ∉ t := fun hi => (fun z => asymm i i z z) (mem_filter.mp (sub hi)).2
    exact mem_powersetCard.mpr ⟨subset_univ _,by simp [vertices,hn,sz]⟩
  have bounded := card_le_card covered
  rw [card_union_of_disjoint disj, card_image_of_injOn (unique r asymm)] at bounded
  simpa [forks,card_sigma,card_powersetCard] using bounded
end FleetHelpers.UniformForks
