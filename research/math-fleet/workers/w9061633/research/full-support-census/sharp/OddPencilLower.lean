import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace E19FullSupport
open Finset

/-- An odd transversal cannot receive any of eleven colors. If it had color c,
every tip outside it would already see c because of its eleven incident lines.
The lines of color c would partition the even tip set into one odd block and
two-element blocks. -/
theorem odd_transversal_lower {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (T : Finset V) (B : F)
    (twelve : T.card=12) (odd : (B.val∩T).card%2=1)
    (others : ∀ a : F, a≠B → (a.val∩T).card=2)
    (saturated : ∀ v∈T, v∉B.val → (F.attach.filter (fun a => v∈a.val)).card=11) :
    ¬∃ c : F → Fin 11, ∀ a b : F,a≠b → (a.val∩b.val).Nonempty → c a≠c b := by
  classical
  rintro ⟨c,proper⟩
  let C := F.attach.filter fun a => c a=c B
  let tips (a : F) := a.val∩T
  have center : B∈C := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,rfl⟩
  have present (v : V) (hv : v∈T) : ∃ a∈C,v∈a.val := by
    by_cases inB : v∈B.val
    · exact ⟨B,center,inB⟩
    let I := F.attach.filter fun a => v∈a.val
    have bound : I.card=11 := saturated v hv inB
    have unique : Set.InjOn c (I : Set F) := by
      intro a ha b hb same
      by_contra ne
      exact proper a b ne ⟨v,Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2⟩⟩ same
    have all : I.image c = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injOn unique,bound,Finset.card_univ,Fintype.card_fin]
    have found : c B∈I.image c := all.symm ▸ Finset.mem_univ _
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp found
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,eq⟩,(Finset.mem_filter.mp ha).2⟩
  have cover : C.biUnion tips=T := by
    ext v
    constructor
    · intro mem
      obtain ⟨a,_,x⟩ := Finset.mem_biUnion.mp mem
      exact (Finset.mem_inter.mp x).2
    · intro mem
      obtain ⟨a,ha,x⟩ := present v mem
      exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_inter.mpr ⟨x,mem⟩⟩
  have apart : (C : Set _).PairwiseDisjoint tips := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro v av bv
    exact proper a b ne ⟨v,Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp av).1,(Finset.mem_inter.mp bv).1⟩⟩
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have total := congrArg Finset.card cover
  rw [Finset.card_biUnion apart,twelve] at total
  have remaining : (∑ a∈C.erase B,(tips a).card)=(C.erase B).card*2 := by
    apply Finset.sum_const_nat
    intro a ha
    exact others a (Finset.mem_erase.mp ha).1
  have split := Finset.add_sum_erase C (fun a => (tips a).card) center
  have bop : (tips B).card%2=1 := odd
  omega

end E19FullSupport
#print axioms E19FullSupport.odd_transversal_lower
