import RamseyGridTransversals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos77Grid

open Finset

noncomputable def cylinder {V : Type} [Fintype V] {t : ℕ} (J : Finset (Fin t)) (S : Finset V) :
    Finset (Fin t→V) := by
  classical
  exact Fintype.piFinset (fun i=>if i∈J then S else univ)

theorem cylinder_card {V : Type} [Fintype V] {t : ℕ} (J : Finset (Fin t)) (S : Finset V) :
    (cylinder J S).card=S.card^J.card*(Fintype.card V)^(t-J.card) := by
  classical
  have yes : univ.filter (fun i : Fin t=>i∈J)=J := by ext i;simp
  have no : univ.filter (fun i : Fin t=>i∉J)=univ\J := by ext i;simp
  calc
    _ = ∏i : Fin t,(if i∈J then S else (univ:Finset V)).card := Fintype.card_piFinset _
    _ = ∏i : Fin t,if i∈J then S.card else Fintype.card V := by
      apply prod_congr rfl
      intro i _
      by_cases h:i∈J <;> simp [h]
    _ = _ := by
      rw [prod_ite,yes,no]
      simp [card_sdiff_of_subset (subset_univ J)]

noncomputable def slotHits {V : Type} {t : ℕ} (S : Finset V) (f : Fin t→V) : Finset (Fin t) := by
  classical
  exact univ.filter (fun i=>f i∈S)

/-- Union bound over all j chosen tuple positions. The right side
is valid even when the words repeat values. -/
theorem word_tail {V : Type} [Fintype V] (t j : ℕ) (S : Finset V) :
    (univ.filter (fun f:Fin t→V=>j≤(slotHits S f).card)).card≤
      t.choose j*(S.card^j*(Fintype.card V)^(t-j)) := by
  classical
  let Jset:=(univ:Finset (Fin t)).powersetCard j
  have sub : univ.filter (fun f:Fin t→V=>j≤(slotHits S f).card)⊆
      Jset.biUnion (fun J=>cylinder J S) := by
    intro f hf
    obtain ⟨J,inside,size⟩:=exists_subset_card_eq (mem_filter.mp hf).2
    apply mem_biUnion.mpr
    refine ⟨J,mem_powersetCard.mpr ⟨subset_univ _,size⟩,?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases yes:i∈J
    · simpa only [if_pos yes] using (mem_filter.mp (inside yes)).2
    · simp [yes]
  have bound:=card_biUnion_le_card_mul Jset (fun J=>cylinder J S)
    (S.card^j*(Fintype.card V)^(t-j)) (by
      intro J hJ
      rw [cylinder_card,(mem_powersetCard.mp hJ).2])
  have size : Jset.card=t.choose j := by simp [Jset]
  exact (card_le_card sub).trans (by simpa only [size] using bound)

def toWord {N M t : ℕ} (Q : Transversal N M t) (i : Fin t) : Vertex N M := (Q.1 i,Q.2 i)

private theorem word_injective {N M t : ℕ} : Function.Injective (@toWord N M t) := by
  intro P Q eq
  apply Prod.ext
  · apply DFunLike.ext
    intro i
    exact congrArg Prod.fst (congrFun eq i)
  · apply DFunLike.ext
    intro i
    exact congrArg Prod.snd (congrFun eq i)

theorem slot_overlap_card {N M t : ℕ} (Q : Transversal N M t) (S : Finset (Vertex N M)) :
    (slotHits S (toWord Q)).card=((sites Q)∩S).card := by
  classical
  let e : Fin t ↪ Vertex N M := ⟨toWord Q,fun _ _ h=>Q.1.injective (congrArg Prod.fst h)⟩
  have image : (slotHits S (toWord Q)).map e=(sites Q)∩S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩:=mem_map.mp hx
      exact mem_inter.mpr ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,(mem_filter.mp hi).2⟩
    · intro hx
      obtain ⟨hit,inS⟩:=mem_inter.mp hx
      obtain ⟨i,_,rfl⟩:=mem_map.mp hit
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,inS⟩,rfl⟩
  rw [←image,card_map]

/-- For each first transversal, this bounds the number of possible
second transversals sharing at least j cells. -/
theorem overlap_tail {N M u : ℕ} (P : Transversal N M u) (t j : ℕ) :
    (univ.filter (fun Q : Transversal N M t=>j≤((sites Q)∩(sites P)).card)).card≤
      t.choose j*(u^j*(N*M)^(t-j)) := by
  classical
  let F:=univ.filter (fun Q : Transversal N M t=>j≤((sites Q)∩(sites P)).card)
  let e : Transversal N M t ↪ (Fin t→Vertex N M) := ⟨toWord,word_injective⟩
  have sub : F.map e⊆univ.filter (fun f : Fin t→Vertex N M=>j≤(slotHits (sites P) f).card) := by
    intro f hf
    obtain ⟨Q,hQ,rfl⟩:=mem_map.mp hf
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change j≤(slotHits (sites P) (toWord Q)).card
    rw [slot_overlap_card]
    exact (mem_filter.mp hQ).2
  have tail:=word_tail t j (sites P)
  rw [sites_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at tail
  exact ((card_map (s:=F) e).symm.le.trans (card_le_card sub)).trans tail

end Erdos77Grid

#print axioms Erdos77Grid.cylinder_card
#print axioms Erdos77Grid.word_tail
#print axioms Erdos77Grid.slot_overlap_card
#print axioms Erdos77Grid.overlap_tail
