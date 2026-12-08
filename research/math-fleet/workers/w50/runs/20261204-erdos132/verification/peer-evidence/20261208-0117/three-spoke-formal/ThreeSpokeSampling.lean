import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.FinCases
import Mathlib.Tactic

namespace Erdos132.ThreeSpokeSampling
open Finset

/-- Six sites can be retained without losing a colour, even when some
colours have only one site. -/
theorem keep_six {α : Type*} (S : Finset α) (g : α → Fin 3)
    (size : 6≤S.card) (occ : ∀ i, ∃ x∈S,g x=i) :
    ∃ X : Fin 6→α, Function.Injective X ∧ (∀i,X i∈S) ∧ Function.Surjective (g ∘ X) := by
  classical
  choose pick mem val using occ
  let seeds := (univ : Finset (Fin 3)).image pick
  have inc : seeds ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem i
  have few : seeds.card ≤ 6 := by
    have h : seeds.card ≤ (univ : Finset (Fin 3)).card := card_image_le
    simpa using h.trans (by decide : (univ : Finset (Fin 3)).card≤6)
  obtain ⟨T,st,ts,sz⟩ := exists_subsuperset_card_eq inc few size
  let e : T ≃ Fin 6 := Finset.equivFinOfCardEq sz
  refine ⟨fun i=>(e.symm i).val, fun a b eq=>e.symm.injective (Subtype.ext eq),
    fun i=>ts (e.symm i).property, ?_⟩
  intro i
  have hi : pick i ∈ T := st (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  refine ⟨e ⟨pick i,hi⟩,?_⟩
  simpa [Function.comp_def] using val i

/-- Keep a specified three-site colour as the anchor triangle. -/
theorem from_four_at {α : Type*} (S : Finset α) (g : α→Fin 4)
    (many : 9≤S.card) (d : Fin 4) (hd : (S.filter (fun x=>g x=d)).card=3)
    (occ : ∀q,∃x∈S,g x=q) :
    ∃ (v : Fin 3→α) (X : Fin 6→α) (c : Fin 6→Fin 3),
      Function.Injective v ∧ Function.Injective X ∧ Function.Surjective c ∧
      (∀j,v j∈S ∧ g (v j)=d) ∧ (∀i,X i∈S ∧ g (X i)=d.succAbove (c i)) := by
  classical
  let F (q : Fin 4) := S.filter (fun x=>g x=q)
  change (F d).card=3 at hd
  let e : F d ≃ Fin 3 := Finset.equivFinOfCardEq hd
  let T := S \ F d
  have sub : F d ⊆ S := filter_subset _ _
  have big : 6≤T.card := by
    have h := card_sdiff_add_card_eq_card sub
    change T.card+(F d).card=S.card at h
    omega
  let label (x : α) : Fin 3 :=
    if h : g x≠d then Classical.choose (Fin.exists_succAbove_eq h) else 0
  have decoded {x} (hx : x∈T) : g x=d.succAbove (label x) := by
    obtain ⟨xs,xd⟩ := mem_sdiff.mp hx
    have ne : g x≠d := fun eq=>xd (mem_filter.mpr ⟨xs,eq⟩)
    simpa only [label,dif_pos ne] using (Classical.choose_spec (Fin.exists_succAbove_eq ne)).symm
  have all (k : Fin 3) : ∃x∈T,label x=k := by
    obtain ⟨x,hx,eq⟩ := occ (d.succAbove k)
    have ht : x∈T := mem_sdiff.mpr ⟨hx,fun h=>
      Fin.succAbove_ne d k (eq.symm.trans (mem_filter.mp h).2)⟩
    exact ⟨x,ht,Fin.succAbove_right_injective ((decoded ht).symm.trans eq)⟩
  obtain ⟨X,xi,mem,sur⟩ := keep_six T label big all
  refine ⟨fun i=>(e.symm i).val,X,label ∘ X,?_,xi,sur,?_,?_⟩
  · intro a b eq
    exact e.symm.injective (Subtype.ext eq)
  · intro i
    exact mem_filter.mp (e.symm i).property
  · intro i
    exact ⟨(mem_sdiff.mp (mem i)).1,decoded (mem i)⟩

/-- Bounded four-child cells of size at least nine contain a full triangle
of one child and six distinct sites meeting the other three children. -/
theorem from_four {α : Type*} (S : Finset α) (g : α→Fin 4)
    (many : 9≤S.card) (small : ∀q,(S.filter (fun x=>g x=q)).card≤3)
    (occ : ∀q,∃x∈S,g x=q) :
    ∃ (d : Fin 4) (v : Fin 3→α) (X : Fin 6→α) (c : Fin 6→Fin 3),
      Function.Injective v ∧ Function.Injective X ∧ Function.Surjective c ∧
      (∀j,v j∈S ∧ g (v j)=d) ∧ (∀i,X i∈S ∧ g (X i)=d.succAbove (c i)) := by
  classical
  let F (q : Fin 4) := S.filter (fun x=>g x=q)
  have choose_big : ∃q,(F q).card=3 := by
    by_contra no
    have sm (q : Fin 4) : (F q).card≤2 := by
      have h := small q
      change (F q).card≤3 at h
      have h' : (F q).card≠3 := fun e=>no ⟨q,e⟩
      omega
    have covered : S ⊆ F 0 ∪ F 1 ∪ F 2 ∪ F 3 := by
      intro x hx
      have h : g x=0 ∨ g x=1 ∨ g x=2 ∨ g x=3 := by
        generalize g x=k
        fin_cases k <;> decide
      simpa [F,hx,or_assoc] using h
    have h := card_le_card covered
    have h₁ := card_union_le (F 0) (F 1)
    have h₂ := card_union_le (F 0 ∪ F 1) (F 2)
    have h₃ := card_union_le (F 0 ∪ F 1 ∪ F 2) (F 3)
    have h0 := sm 0
    have h1 := sm 1
    have h2 := sm 2
    have h3 := sm 3
    omega
  obtain ⟨d,hd⟩ := choose_big
  exact ⟨d,from_four_at S g many d hd occ⟩

#print axioms from_four_at
#print axioms keep_six
#print axioms from_four
end Erdos132.ThreeSpokeSampling
