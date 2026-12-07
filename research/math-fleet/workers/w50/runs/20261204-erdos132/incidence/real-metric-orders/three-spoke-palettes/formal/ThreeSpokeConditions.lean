import ThreeSpokeNormTapes

namespace Erdos132.ThreeSpokeProfiles
open Finset

/-- Only the following three conditions are used by the arithmetic screen:
four common neighbours of the chosen pair, a potential triangle among
them, and a triangle of external edges anywhere in the eligible bank. -/
structure Necessary (i j : Code) (eligible : Code→Prop)
    (edge cross : Code→Code→Prop) : Prop where
  first : eligible i
  second : eligible j
  common : ∃ C : Finset Code, 4≤C.card ∧
    (∀p∈C, eligible p ∧ p≠i ∧ p≠j ∧ edge i p ∧ edge j p) ∧
    ∃p∈C, ∃q∈C, ∃r∈C, p≠q ∧ p≠r ∧ q≠r ∧ edge p q ∧ edge p r ∧ edge q r
  external : ∃p, ∃q, ∃r, eligible p ∧ eligible q ∧ eligible r ∧
    p≠q ∧ p≠r ∧ q≠r ∧ cross p q ∧ cross p r ∧ cross q r

theorem six_necessary (w : Fin 6→Code) (inj : Function.Injective w)
    (child : Fin 6→Fin 3) (surj : Function.Surjective child)
    (i j : Fin 6) (ij : i≠j)
    (eligible : Code→Prop) (edge cross : Code→Code→Prop)
    (accept : ∀s,eligible (w s)) (pairs : ∀s t,s≠t→edge (w s) (w t))
    (across : ∀s t,child s≠child t→cross (w s) (w t)) :
    Necessary (w i) (w j) eligible edge cross := by
  classical
  refine ⟨accept i,accept j,?_,?_⟩
  · let T := ((univ : Finset (Fin 6)).erase i).erase j
    have hji : j∈(univ : Finset (Fin 6)).erase i := mem_erase.mpr ⟨ij.symm,mem_univ _⟩
    have size : T.card=4 := by simp only [T,card_erase_of_mem hji,
      card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] <;> decide
    let C := T.image w
    have cs : C.card=4 := (card_image_of_injective _ inj).trans size
    refine ⟨C,cs.ge,?_,?_⟩
    · intro p hp
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
      have nj := (mem_erase.mp hs).1
      have ni := (mem_erase.mp (mem_erase.mp hs).2).1
      exact ⟨accept _,fun e=>ni (inj e),fun e=>nj (inj e),pairs _ _ ni.symm,pairs _ _ nj.symm⟩
    · obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr⟩ := two_lt_card_iff.mp (show 2<C.card by omega)
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
      exact ⟨w s,mem_image_of_mem _ hs,w t,mem_image_of_mem _ ht,w u,mem_image_of_mem _ hu,
        pq,pr,qr,pairs _ _ (fun e=>pq (congrArg w e)),pairs _ _ (fun e=>pr (congrArg w e)),
        pairs _ _ (fun e=>qr (congrArg w e))⟩
  · obtain ⟨p,hp⟩ := surj 0
    obtain ⟨q,hq⟩ := surj 1
    obtain ⟨r,hr⟩ := surj 2
    have pq : child p≠child q := by rw [hp,hq]; decide
    have pr : child p≠child r := by rw [hp,hr]; decide
    have qr : child q≠child r := by rw [hq,hr]; decide
    exact ⟨w p,w q,w r,accept _,accept _,accept _,fun e=>pq (congrArg child (inj e)),
      fun e=>pr (congrArg child (inj e)),fun e=>qr (congrArg child (inj e)),
      across _ _ pq,across _ _ pr,across _ _ qr⟩

theorem common_child (child : Fin 6→Fin 3) :
    ∃i j, i≠j ∧ child i=child j := by
  classical
  by_contra! no
  have inj : Function.Injective child := fun i j h => Classical.byContradiction (fun ne => no i j ne h)
  have impossible := Fintype.card_le_of_injective child inj
  norm_num at impossible

#print axioms six_necessary
#print axioms common_child
end Erdos132.ThreeSpokeProfiles
