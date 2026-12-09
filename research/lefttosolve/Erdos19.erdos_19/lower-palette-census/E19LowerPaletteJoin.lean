import E19PaletteJoin

namespace E19LowerPaletteJoin
open E19PaletteDecision

/-- The difficult branch has a checked table at both palette bounds. -/
def TwelveCovered (rows : List Nat) : Prop :=
  (∃ i < 12, ∀ m ∈ rows, m.testBit i = false) ∨
  (∃ c : Nat → Fin 5, ∀ m ∈ rows, ∀ n ∈ rows, m ≠ n → m &&& n ≠ 0 → c m ≠ c n) ∨
  (∃ target code, rows.Perm target ∧ E19Packed.good 12 (target,code) = true ∧
    E19Packed.good 13 (target,code) = true)

theorem certify {bank : List (List Nat × Nat)} {rows : List Nat} {v : Verdict}
    (twelve : bank.all (E19Packed.good 12) = true)
    (thirteen : bank.all (E19Packed.good 13) = true)
    (checked : accepts (bank.map Prod.fst) rows v = true) : TwelveCovered rows := by
  rcases accepted_cases checked with small | five | ⟨target,member,perm⟩
  · exact Or.inl small
  · exact Or.inr (Or.inl five)
  · obtain ⟨⟨r,code⟩,found,eq⟩ := List.mem_map.mp member
    change r = target at eq
    subst target
    exact Or.inr (Or.inr ⟨r,code,perm,List.all_eq_true.mp twelve _ found,
      List.all_eq_true.mp thirteen _ found⟩)

theorem page_covered {bank : List (List Nat × Nat)} {page : List (List Nat × Verdict)}
    (twelve : bank.all (E19Packed.good 12) = true) (thirteen : bank.all (E19Packed.good 13) = true)
    (checked : page.all (fun p => accepts (bank.map Prod.fst) p.1 p.2) = true) :
    ∀ p ∈ page, TwelveCovered p.1 :=
  fun _ hp => certify twelve thirteen (List.all_eq_true.mp checked _ hp)

def CoveredList (models : List (List Nat)) : Prop := ∀ m ∈ models, TwelveCovered m

theorem page_models (page : List (List Nat × Verdict)) (verified : ∀ p ∈ page, TwelveCovered p.1) :
    CoveredList (page.map Prod.fst) := by
  intro m hm
  obtain ⟨p,member,rfl⟩ := List.mem_map.mp hm
  exact verified p member

theorem append {a b : List (List Nat)} (left : CoveredList a) (right : CoveredList b) :
    CoveredList (a ++ b) := by
  intro m hm
  rcases List.mem_append.mp hm with inside | inside
  · exact left _ inside
  · exact right _ inside

theorem forget {rows : List Nat} (h : TwelveCovered rows) : E19PaletteDecision.Covered rows := by
  rcases h with small | five | ⟨target,code,perm,_,good⟩
  · exact Or.inl small
  · exact Or.inr (Or.inl five)
  · exact Or.inr (Or.inr ⟨target,code,perm,good⟩)

theorem forgetList {models : List (List Nat)} (h : CoveredList models) :
    E19PaletteJoin.CoveredList models := fun m hm => forget (h m hm)

end E19LowerPaletteJoin
#print axioms E19LowerPaletteJoin.certify
#print axioms E19LowerPaletteJoin.page_covered
#print axioms E19LowerPaletteJoin.page_models
#print axioms E19LowerPaletteJoin.append
#print axioms E19LowerPaletteJoin.forget
#print axioms E19LowerPaletteJoin.forgetList
