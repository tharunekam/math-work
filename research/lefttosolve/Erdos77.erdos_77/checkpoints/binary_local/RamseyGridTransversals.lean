import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Tauto

namespace Erdos77Grid

open Finset

abbrev Vertex (N M : ℕ) := Fin N × Fin M
abbrev Transversal (N M t : ℕ) := (Fin t ↪ Fin N) × (Fin t ↪ Fin M)

def separated {N M : ℕ} (S : Finset (Vertex N M)) : Prop :=
  ∀x∈S,∀y∈S,x≠y → x.1≠y.1 ∧ x.2≠y.2

noncomputable def freshEdges (N M : ℕ) : Finset (Finset (Vertex N M)) := by
  classical
  exact (univ.powersetCard 2).filter separated

def sites {N M t : ℕ} (P : Transversal N M t) : Finset (Vertex N M) :=
  univ.map ⟨fun i => (P.1 i,P.2 i),fun _ _ h=>P.1.injective (congrArg Prod.fst h)⟩

theorem sites_card {N M t : ℕ} (P : Transversal N M t) : (sites P).card=t := by
  simp [sites]

theorem sites_separated {N M t : ℕ} (P : Transversal N M t) : separated (sites P) := by
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩:=mem_map.mp hx
  obtain ⟨j,_,rfl⟩:=mem_map.mp hy
  have diff:i≠j:=fun h => ne (by cases h;rfl)
  exact ⟨fun h=>diff (P.1.injective h),fun h=>diff (P.2.injective h)⟩

theorem transversal_free {N M : ℕ} {S : Finset (Vertex N M)} (free : separated S) :
    S.powersetCard 2⊆freshEdges N M := by
  classical
  intro e he
  have edge:=mem_powersetCard.mp he
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,edge.2⟩,?_⟩
  intro x hx y hy ne
  exact free x (edge.1 hx) y (edge.1 hy) ne

/-- Fixed colors on row and column edges may be arbitrary. A labeled
transversal only tests its randomly completed fresh edges. -/
theorem old_colors_irrelevant {N M t : ℕ} (P : Transversal N M t)
    (old fresh : Finset (Finset (Vertex N M))) :
    (∀e∈(sites P).powersetCard 2,if e∈freshEdges N M then e∈fresh else e∈old) ↔
      (sites P).powersetCard 2⊆fresh := by
  classical
  have sub:=transversal_free (sites_separated P)
  constructor
  · intro all e he
    simpa only [if_pos (sub he)] using all e he
  · intro all e he
    simpa only [if_pos (sub he)] using all he

/-- Each set of red edges between diagonal-transversal points fixes
exactly choose(t,2) independent bits of the unused grid edges. -/
theorem red_extensions {N M t : ℕ} (P : Transversal N M t) :
    (Finset.Icc ((sites P).powersetCard 2) (freshEdges N M)).card =
      2^((freshEdges N M).card-t.choose 2) := by
  rw [card_Icc_finset (transversal_free (sites_separated P)),card_powersetCard,sites_card]

private theorem edge_inter {V : Type} [DecidableEq V] (S T : Finset V) :
    (S.powersetCard 2)∩(T.powersetCard 2)=(S∩T).powersetCard 2 := by
  ext e
  simp only [mem_inter,mem_powersetCard,subset_inter_iff]
  tauto

/-- The entire dependence of two red-transversal events comes from the
unordered pairs inside their common vertex set. -/
theorem joint_red_extensions {N M t u : ℕ} (P : Transversal N M t) (Q : Transversal N M u) :
    (Finset.Icc (((sites P).powersetCard 2)∪((sites Q).powersetCard 2)) (freshEdges N M)).card =
      2^((freshEdges N M).card-(t.choose 2+u.choose 2-((sites P)∩(sites Q)).card.choose 2)) := by
  have A:=transversal_free (sites_separated P)
  have B:=transversal_free (sites_separated Q)
  rw [card_Icc_finset (union_subset A B)]
  have sum:=card_union_add_card_inter ((sites P).powersetCard 2) ((sites Q).powersetCard 2)
  rw [edge_inter,card_powersetCard,card_powersetCard,card_powersetCard,sites_card,sites_card] at sum
  congr 2
  omega

/-- This is the exact marked completion count for the family of all
ordered grid transversals. Each unlabelled transversal has t! orders. -/
theorem total_marked_red_extensions (N M t : ℕ) :
    (∑P : Transversal N M t,(Finset.Icc ((sites P).powersetCard 2) (freshEdges N M)).card)=
      (N.descFactorial t*M.descFactorial t)*2^((freshEdges N M).card-t.choose 2) := by
  classical
  simp_rw [red_extensions]
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fin,nsmul_eq_mul]

end Erdos77Grid

#print axioms Erdos77Grid.sites_card
#print axioms Erdos77Grid.sites_separated
#print axioms Erdos77Grid.transversal_free
#print axioms Erdos77Grid.old_colors_irrelevant
#print axioms Erdos77Grid.red_extensions
#print axioms Erdos77Grid.joint_red_extensions
#print axioms Erdos77Grid.total_marked_red_extensions
