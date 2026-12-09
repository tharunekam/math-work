import EightCatalogue

namespace Erdos19.EightSearch

structure Bundle where
  core : List Nat
  counts : List Nat
  tags : List Nat

def Bundle.good (b : Bundle) : Bool := witnessed catalogue (eightForms b.core b.counts) b.tags

def Bundle.key (b : Bundle) := (b.core,b.counts)

def viableBases : List (List Nat × List Nat) :=
  E19Seven.cores.flatMap fun core =>
    (E19Seven.privateChoices (E19Seven.degrees core)).filterMap fun counts =>
      if (E19Seven.baseSites core counts).length≤13 ∧ E19Seven.spentCost core counts+4≤23
      then some (core,counts) else none

theorem represented_in_checked_bundle (b : Bundle) (checked : b.good=true)
    (form : List Nat) (present : form∈eightForms b.core b.counts) :
    ∃ idx masks order, catalogue[idx]?=some masks ∧ order.Perm (List.range 8) ∧
      (modelColumns masks order).Perm form := by
  obtain ⟨tag,_,ok⟩:=all_witnesses_sound catalogue _ _ checked form present
  obtain ⟨masks,order,source,perm,aligned⟩:=witness_sound ok
  exact ⟨tag%256,masks,order,source,perm,aligned⟩

end Erdos19.EightSearch
