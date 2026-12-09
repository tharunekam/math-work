import E19PaletteJoin

namespace E19DirectPaletteEvidence
open E19PaletteDecision E19PaletteJoin

inductive Outcome where
  | smaller
  | five (code : Nat)
  | physical (code : Nat)

def accepts (rows : List Nat) : Outcome → Bool
  | .smaller => E19PaletteDecision.accepts [] rows .smaller
  | .five code => fiveOK rows code
  | .physical code => E19Packed.Fast.quick 12 (rows,code)

private theorem weaken_scan {lo hi : Nat} (le : lo ≤ hi) (xs : List E19Packed.Fast.Row)
    (used : Nat → Nat) (ok : E19Packed.Fast.scan lo xs used = true) :
    E19Packed.Fast.scan hi xs used = true := by
  induction xs generalizing used with
  | nil => rfl
  | cons a xs ih =>
    have facts : a.2 < lo ∧ (used a.2 &&& a.1) = 0 ∧
        E19Packed.Fast.scan lo xs (E19Packed.Fast.mark used a) = true := by
      simpa only [E19Packed.Fast.scan,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using ok
    simp only [E19Packed.Fast.scan,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc]
    exact ⟨Nat.lt_of_lt_of_le facts.1 le,facts.2.1,ih _ facts.2.2⟩

theorem good_thirteen {rows : List Nat} {code : Nat} (ok : E19Packed.Fast.quick 12 (rows,code) = true) :
    E19Packed.good 13 (rows,code) = true :=
  E19Packed.Fast.quick_sound 13 _ (weaken_scan (by decide : 12 ≤ 13) _ _ ok)

theorem covered {rows : List Nat} {out : Outcome} (h : accepts rows out = true) : Covered rows := by
  cases out with
  | smaller =>
    exact E19PaletteDecision.certified (bank := []) (v := .smaller) rfl h
  | five code => exact Or.inr (Or.inl (five_sound h))
  | physical code => exact Or.inr (Or.inr ⟨rows,code,List.Perm.refl _,good_thirteen h⟩)

theorem classify_page (page : List (List Nat × Outcome))
    (ok : page.all (fun entry => accepts entry.1 entry.2) = true) : CoveredList (page.map Prod.fst) := by
  intro model member
  obtain ⟨entry,inside,rfl⟩ := List.mem_map.mp member
  exact covered (List.all_eq_true.mp ok entry inside)

end E19DirectPaletteEvidence
#print axioms E19DirectPaletteEvidence.good_thirteen
#print axioms E19DirectPaletteEvidence.covered
#print axioms E19DirectPaletteEvidence.classify_page
