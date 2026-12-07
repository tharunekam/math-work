import Mathlib

namespace Erdos132.PunctureFibers

open scoped Classical BigOperators

/-- If every full fiber except one has at least two sites, erasing h
sites can destroy at most ceil(h/2) distinct recorded values. -/
theorem loss {α β : Type*} [DecidableEq α] [DecidableEq β] (G B : Finset α) (f : α→β)
    (exception : β) (double : ∀y∈G.image f,y≠exception →
      ∃u∈G,∃v∈G,u≠v ∧ f u=y ∧ f v=y) :
    2*(G.image f\B.image f).card≤(G\B).card+1 := by
  classical
  let L := G.image f\B.image f
  let T := (G\B).filter (fun x => f x∈L)
  have maps : Set.MapsTo f (↑T : Set α) (↑L : Set β) :=
    fun _ h => (Finset.mem_filter.mp h).2
  have count := Finset.card_eq_sum_card_fiberwise maps
  have transfer {y : β} (hy : y∈L) {u : α} (ug : u∈G) (fu : f u=y) :
      u∈T.filter (fun z => f z=y) := by
    have miss : u∉B := fun inB => (Finset.mem_sdiff.mp hy).2 (fu ▸ Finset.mem_image_of_mem f inB)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ug,miss⟩,fu.symm ▸ hy⟩,fu⟩
  have bound (y : β) (hy : y∈L) :
      2≤(T.filter (fun x => f x=y)).card+(if y=exception then 1 else 0) := by
    have full := (Finset.mem_sdiff.mp hy).1
    by_cases special : y=exception
    · obtain ⟨u,ug,fu⟩ := Finset.mem_image.mp full
      have p := Finset.card_pos.mpr ⟨u,transfer hy ug fu⟩
      simp only [if_pos special]
      omega
    · obtain ⟨u,ug,v,vg,ne,fu,fv⟩ := double y full special
      have p := Finset.one_lt_card.mpr ⟨u,transfer hy ug fu,v,transfer hy vg fv,ne⟩
      simp only [if_neg special,Nat.add_zero]
      omega
  have sums := Finset.sum_le_sum (s:=L) bound
  rw [Finset.sum_add_distrib,←count] at sums
  have penalty : (∑y∈L,if y=exception then 1 else 0 : ℕ)≤1 := by
    by_cases mem : exception∈L <;> simp [mem]
  have small : T.card≤(G\B).card := Finset.card_filter_le _ _
  simp only [Finset.sum_const,nsmul_eq_mul] at sums
  change 2*L.card≤(G\B).card+1
  omega

theorem surviving {α β : Type*} [DecidableEq α] [DecidableEq β] (G B : Finset α)
    (f : α→β) (exception : β) (double : ∀y∈G.image f,y≠exception →
      ∃u∈G,∃v∈G,u≠v ∧ f u=y ∧ f v=y) {h m : ℕ}
    (holes : (G\B).card≤h) (enough : m+1≤(G.image f).card) :
    m+1≤(B.image f).card+(h+1)/2 := by
  have lost := loss G B f exception double
  have parts := Finset.card_sdiff_add_card_inter (G.image f) (B.image f)
  have included : G.image f∩B.image f⊆B.image f := Finset.inter_subset_right
  have inter := Finset.card_le_card included
  omega

/-- The intersection with each original chord class loses at most two
directed incidences per omitted point. -/
theorem rotation_survival {α : Type*} [DecidableEq α] (G B : Finset α) (step : α→α)
    (inj : Function.Injective step) (stable : ∀x∈G,step x∈G) :
    G.card≤(B.filter (fun x => step x∈B)).card+2*(G\B).card := by
  classical
  let miss := (G∩B).filter (fun x => step x∉B)
  let good := (G∩B).filter (fun x => step x∈B)
  have maps : miss.image step⊆G\B := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨both,out⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_sdiff.mpr ⟨stable x (Finset.mem_inter.mp both).1,out⟩
  have less := Finset.card_le_card maps
  rw [Finset.card_image_of_injective _ inj] at less
  have union : good∪miss=G∩B := by ext x;simp [good,miss];tauto
  have sum := Finset.card_union_le good miss
  rw [union] at sum
  have sub : good⊆B.filter (fun x => step x∈B) := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp a).2,b⟩
  have smaller := Finset.card_le_card sub
  have part := Finset.card_sdiff_add_card_inter G B
  omega

#print axioms loss
#print axioms surviving
#print axioms rotation_survival

end Erdos132.PunctureFibers
