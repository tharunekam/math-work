import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace E19FullSupport
open Finset

/-- A nonedge permits the only color identification needed on six vertices. -/
theorem six_clique {V : Type*} [DecidableEq V] (S : Finset (Finset V)) (six : S.card=6)
    (hard : ¬∃ c : S → Fin 5, ∀ a b : S, a≠b → (a.val ∩ b.val).Nonempty → c a≠c b) :
    ∀ a∈S, ∀ b∈S, a≠b → (a∩b).Nonempty := by
  classical
  intro a ha b hb ab
  by_contra disj
  have q : Fintype.card (S.erase a)=5 := by
    rw [Fintype.card_coe,Finset.card_erase_of_mem ha,six]
  let colors : (S.erase a) ≃ Fin 5 := Fintype.equivFinOfCardEq q
  let fold (x : S) : S.erase a :=
    if h : x.val=a then ⟨b,Finset.mem_erase.mpr ⟨ab.symm,hb⟩⟩
    else ⟨x.val,Finset.mem_erase.mpr ⟨h,x.property⟩⟩
  apply hard
  refine ⟨fun x => colors (fold x),?_⟩
  intro x y xy meet eq
  have same := congrArg Subtype.val (colors.injective eq)
  by_cases hx : x.val=a
  · by_cases hy : y.val=a
    · exact xy (Subtype.ext (hx.trans hy.symm))
    · have by' : b=y.val := by simpa only [fold,dif_pos hx,dif_neg hy] using same
      exact disj (by simpa only [hx,←by'] using meet)
  · by_cases hy : y.val=a
    · have xb : x.val=b := by simpa only [fold,dif_neg hx,dif_pos hy] using same
      exact disj (by simpa only [xb,hy,Finset.inter_comm b a] using meet)
    · exact xy (Subtype.ext (by simpa only [fold,dif_neg hx,dif_neg hy] using same))

/-- Erasing the hub separates the disjoint petals of a linear pencil. -/
theorem erased_pairwise (S : Finset (Finset (Fin 13))) (v : Fin 13)
    (linear : ∀ a∈S, ∀ b∈S, a≠b → (a∩b).card≤1)
    (hub : ∀ a∈S, v∈a) : (S : Set _).PairwiseDisjoint (fun b => b.erase v) := by
  classical
  intro a ha b hb ne
  apply Finset.disjoint_left.mpr
  intro t ta tb
  obtain ⟨tv,ta'⟩ := Finset.mem_erase.mp ta
  have tb' := (Finset.mem_erase.mp tb).2
  exact tv (Finset.card_le_one.mp (linear a ha b hb ne) t (Finset.mem_inter.mpr ⟨ta',tb'⟩)
    v (Finset.mem_inter.mpr ⟨hub a ha,hub b hb⟩))

/-- Six disjoint petals, each of size at least two, fill the twelve non-hub
points. In particular every line has exactly two tips. -/
theorem two_tips (S : Finset (Finset (Fin 13))) (six : S.card=6) (v : Fin 13)
    (linear : ∀ a∈S, ∀ b∈S, a≠b → (a∩b).card≤1)
    (hub : ∀ a∈S, v∈a) (big : ∀ a∈S, 3≤a.card) :
    ∀ a∈S, (a.erase v).card=2 := by
  classical
  have inside : S.biUnion (fun a => a.erase v) ⊆ Finset.univ.erase v := by
    intro t ht
    obtain ⟨a,_,mem⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp mem).1,Finset.mem_univ _⟩
  have cap := Finset.card_le_card inside
  rw [Finset.card_biUnion (erased_pairwise S v linear hub),
    Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ,Fintype.card_fin] at cap
  have lower (a : Finset (Fin 13)) (ha : a∈S) : 2≤(a.erase v).card := by
    rw [Finset.card_erase_of_mem (hub a ha)]
    have := big a ha
    omega
  intro a ha
  have left : ∑ b∈S.erase a,(2 : ℕ) ≤ ∑ b∈S.erase a,(b.erase v).card :=
    Finset.sum_le_sum fun b hb => lower b (Finset.mem_of_mem_erase hb)
  have rest : 10≤∑ b∈S.erase a,(b.erase v).card := by
    simpa only [Finset.sum_const,Finset.card_erase_of_mem ha,six,smul_eq_mul] using left
  have all := Finset.add_sum_erase S (fun b : Finset (Fin 13) => (b.erase v).card) ha
  have pos := lower a ha
  omega

end E19FullSupport
