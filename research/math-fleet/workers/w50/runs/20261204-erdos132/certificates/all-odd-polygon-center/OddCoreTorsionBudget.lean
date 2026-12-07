import Mathlib

namespace Erdos132.OddCoreTorsionBudget

open Finset
open scoped BigOperators Classical

private theorem singleton_penalty {α : Type*} [DecidableEq α] (I : Finset α) (a : α) :
    (∑x∈I,if x=a then 2 else 0 : ℕ)≤2 := by
  by_cases h : a∈I <;> simp [h]

/-- The old positive chords have two presentations and the axial spoke
row has only one possible singleton. The input tally has already counted
individual pairs of torsion points rather than distinct distance values. -/
theorem old_values {α : Type*} [DecidableEq α] (I : Finset α) (a : α) (u v : α→ℕ)
    (hu : ∀x∈I,1≤u x) (regular : ∀x∈I,x≠a → 2≤u x) (hv : ∀x∈I,2≤v x)
    (torsion : (∑x∈I,u x*v x)≤44) : I.card≤11 := by
  have per (x : α) (hx : x∈I) : 4≤u x*v x+(if x=a then 2 else 0) := by
    by_cases hit : x=a
    · have lo := Nat.mul_le_mul (hu x hx) (hv x hx)
      simp only [if_pos hit]
      omega
    · have lo := Nat.mul_le_mul (regular x hx hit) (hv x hx)
      simp only [if_neg hit,Nat.add_zero]
      omega
  have total := Finset.sum_le_sum (s:=I) per
  rw [Finset.sum_add_distrib] at total
  simp only [Finset.sum_const,nsmul_eq_mul] at total
  have extra := singleton_penalty I a
  omega

/-- Both axial rows have at most one singleton. Their two exceptional
values may coincide. -/
theorem other_values {α : Type*} [DecidableEq α] (I : Finset α) (a b : α) (u v : α→ℕ)
    (hu : ∀x∈I,1≤u x) (hv : ∀x∈I,1≤v x)
    (ru : ∀x∈I,x≠a → 2≤u x) (rv : ∀x∈I,x≠b → 2≤v x)
    (torsion : (∑x∈I,u x*v x)≤44) : I.card≤12 := by
  have per (x : α) (hx : x∈I) :
      4≤u x*v x+(if x=a then 2 else 0)+(if x=b then 2 else 0) := by
    by_cases ha : x=a <;> by_cases hb : x=b
    · simp only [if_pos ha,if_pos hb]
      omega
    · have lo := Nat.mul_le_mul (hu x hx) (rv x hx hb)
      simp only [if_pos ha,if_neg hb,Nat.add_zero]
      omega
    · have lo := Nat.mul_le_mul (ru x hx ha) (hv x hx)
      simp only [if_neg ha,if_pos hb,Nat.add_zero]
      omega
    · have lo := Nat.mul_le_mul (ru x hx ha) (rv x hx hb)
      simp only [if_neg ha,if_neg hb,Nat.add_zero]
      omega
  have total := Finset.sum_le_sum (s:=I) per
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at total
  have e := singleton_penalty I a
  have f := singleton_penalty I b
  omega

theorem incompatible {α : Type*} [DecidableEq α] (P Q O : Finset α) {m : ℕ}
    (large : 36≤m) (pSize : m+1≤P.card) (qSize : m+1≤Q.card)
    (oldP : (P∩O).card≤12) (oldQ : (Q∩O).card≤12) (overlap : (P∩Q).card≤12) :
    m+1<((P\O)∪(Q\O)).card := by
  have sub : (P\O)∩(Q\O)⊆P∩Q := by
    intro x hx
    obtain ⟨l,r⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_sdiff.mp l).1,(mem_sdiff.mp r).1⟩
  have inter := (card_le_card sub).trans overlap
  have a := card_sdiff_add_card_inter P O
  have b := card_sdiff_add_card_inter Q O
  have c := card_union_add_card_inter (P\O) (Q\O)
  omega

/-- Angular labels absent from both internal rings and both center labels
are supplied only by the cross pairs. -/
theorem surviving_cross {α : Type*} [DecidableEq α] (P I J : Finset α) (a b : α)
    (first : (P∩I).card≤11) (second : (P∩J).card≤11) :
    P.card≤(((P\I)\J)\{a,b}).card+24 := by
  have sub : (P\I)∩J⊆P∩J := by
    intro x hx
    obtain ⟨l,r⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_sdiff.mp l).1,r⟩
  have h := (card_le_card sub).trans second
  have two : ({a,b}:Finset α).card≤2 := by
    have hi := Finset.card_insert_le a ({b}:Finset α)
    simpa using hi
  have incl : ((P\I)\J)∩{a,b}⊆({a,b}:Finset α) := by
    intro x hx
    exact (mem_inter.mp hx).2
  have bound := (card_le_card incl).trans two
  have x := card_sdiff_add_card_inter P I
  have y := card_sdiff_add_card_inter (P\I) J
  have z := card_sdiff_add_card_inter ((P\I)\J) ({a,b}:Finset α)
  omega

#print axioms old_values
#print axioms other_values
#print axioms incompatible
#print axioms surviving_cross

end Erdos132.OddCoreTorsionBudget
