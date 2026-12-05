import FleetHelpers.OrderedTripleCount
import Mathlib.Tactic.FinCases

namespace FleetHelpers.RepeatedWords
open Finset FleetHelpers.OrderedTripleCount
variable {V : Type*} [DecidableEq V]

def word (p : Fin 3 × (V×V)) : V×V×V :=
  if p.1=0 then (p.2.1,p.2.1,p.2.2)
  else if p.1=1 then (p.2.1,p.2.2,p.2.1)
  else (p.2.2,p.2.1,p.2.1)

def decode (v : V×V×V) : Fin 3 × (V×V) :=
  if v.1=v.2.1 then (0,(v.1,v.2.2))
  else if v.1=v.2.2 then (1,(v.1,v.2.1))
  else (2,(v.2.1,v.1))

theorem decode_word (l : Fin 3) (i j : V) (h : i≠j) :
    decode (word (l,(i,j)))=(l,(i,j)) := by
  fin_cases l <;> simp [decode,word,h,Ne.symm h]

def distinct (x : V×V×V) : Prop := x.1≠x.2.1 ∧ x.1≠x.2.2 ∧ x.2.1≠x.2.2

theorem distinct_record (H : Finset (Finset V)) {t : Tagged V} (ht : t∈records H) :
    distinct (triple t) := by
  rcases t with ⟨e,i,j,k⟩
  simp only [records,mem_sigma,mem_erase] at ht
  obtain ⟨_,_,⟨ji,_⟩,kj,ki,_⟩ := ht
  exact ⟨Ne.symm ji,Ne.symm ki,Ne.symm kj⟩

omit [DecidableEq V] in
theorem word_not_distinct (l : Fin 3) (i j : V) : ¬ distinct (word (l,(i,j))) := by
  fin_cases l <;> simp [word,distinct]

/-- A directed pair accounts for each of the three words with its first
vertex doubled, independently of all six permutations of each ordinary edge. -/
theorem augmented [Fintype V] (H : Finset (Finset V)) (hu : ∀ e∈H,e.card=3)
    (P : V→V→V→Prop) [DecidablePred (fun t : V×V×V=>P t.1 t.2.1 t.2.2)]
    (sub : ∀ i j k,({i,j,k}:Finset V)∈H → P i j k)
    (A : Finset (V×V)) (loop : ∀ p∈A,p.1≠p.2)
    (repeats : ∀ p∈A,P p.1 p.1 p.2 ∧ P p.1 p.2 p.1 ∧ P p.2 p.1 p.1) :
    6*H.card+3*A.card≤(univ.filter (fun t : V×V×V=>P t.1 t.2.1 t.2.2)).card := by
  let U := (records H).image triple
  let L := (univ : Finset (Fin 3)) ×ˢ A
  let W := L.image word
  have inj : Set.InjOn word (L : Set (Fin 3 × (V×V))) := by
    rintro ⟨l,i,j⟩ h ⟨m,a,b⟩ h' eq
    have e := congrArg decode eq
    simpa only [decode_word l i j (loop (i,j) (mem_product.mp h).2),
      decode_word m a b (loop (a,b) (mem_product.mp h').2)] using e
  have dis : Disjoint U W := by
    apply disjoint_left.mpr
    intro t ht hw
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨⟨l,i,j⟩,_,eq⟩ := mem_image.mp hw
    exact word_not_distinct l i j (eq.symm ▸ distinct_record H hs)
  have incl : U∪W⊆univ.filter (fun t : V×V×V=>P t.1 t.2.1 t.2.2) := by
    intro t ht
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp ht with u|w
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp u
      apply sub
      change {s.2.1,s.2.2.1,s.2.2.2}∈H
      rw [recover H hu s hs]
      exact (mem_sigma.mp hs).1
    · obtain ⟨⟨l,i,j⟩,h,rfl⟩ := mem_image.mp w
      obtain ⟨a,b,c⟩ := repeats (i,j) (mem_product.mp h).2
      fin_cases l
      · exact a
      · exact b
      · exact c
  have le := card_le_card incl
  rw [card_union_of_disjoint dis] at le
  simpa only [U,W,card_image_of_injOn (injective_on H hu),card_records H hu,
    card_image_of_injOn inj,L,card_product,card_univ,Fintype.card_fin] using le

#print axioms augmented
end FleetHelpers.RepeatedWords
