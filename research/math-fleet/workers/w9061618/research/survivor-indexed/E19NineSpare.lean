import E19SurvivorSafety

namespace E19NineSpare
open E19LayerWitness E19CensusInduction E19IndexedCensus E19SurvivorSafety E19SurvivorRouter
open E19Unordered

def Leaf (p : List Nat) : Prop :=
  (∃ k code, allowsCut p k code = true) ∨ ∃ code, E19Packed.good 12 (p,code) = true

def SplitList (models : List (List Nat)) : Prop := ∀ p ∈ models, Leaf p

inductive Outcome where
  | cut (k code : Nat)
  | twelve (code : Nat)

def accepts (p : List Nat) : Outcome → Bool
  | .cut k code => allowsCut p k code
  | .twelve code => E19Packed.Fast.quick 12 (p,code)

theorem leaf {p : List Nat} {out : Outcome} (ok : accepts p out = true) : Leaf p := by
  cases out with
  | cut k code => exact Or.inl ⟨k,code,ok⟩
  | twelve code => exact Or.inr ⟨code,E19Packed.Fast.quick_sound 12 _ ok⟩

theorem page (entries : List (List Nat × Outcome))
    (ok : entries.all (fun e => accepts e.1 e.2) = true) : SplitList (entries.map Prod.fst) := by
  intro p member
  obtain ⟨entry,h,rfl⟩ := List.mem_map.mp member
  exact leaf (List.all_eq_true.mp ok entry h)

theorem append {left right : List (List Nat)} (a : SplitList left) (b : SplitList right) :
    SplitList (left ++ right) := by
  intro p h
  rcases List.mem_append.mp h with hl | hr
  · exact a p hl
  · exact b p hr

theorem transfer {bank : Bank} (checked : SplitList bank.rows) {old : List Nat}
    (known : Alternative bank old) (legal : Legal old) (nd : old.Nodup) :
    SafePrefix old ∨ ∃ model code, Equivalent 12 old model ∧ E19Packed.good 12 (model,code) = true := by
  rcases known with safe | ⟨p,hp,iso⟩
  · exact Or.inl safe
  · rcases checked p hp with ⟨k,code,cut⟩ | ⟨code,twelve⟩
    · exact Or.inl (cut_is_safe legal nd iso cut)
    · exact Or.inr ⟨p,code,iso,twelve⟩

end E19NineSpare
#print axioms E19NineSpare.leaf
#print axioms E19NineSpare.page
#print axioms E19NineSpare.append
#print axioms E19NineSpare.transfer
