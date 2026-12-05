module

prelude
public import CofactorListBudget
public import CofactorListEscape
import Init.RCases

public section

namespace A154258.CofactorLists

/-- An end-to-end finite cofactor certificate. Each component has a list of
pairwise-coprime divisors and an integer exponent bound. The component lists
may overlap. Every covered divisor must lie in one of the listed components. -/
theorem escape_from_components
    (holes : List Nat) (parts : List (List Nat × Nat)) (value : List Nat × Nat → Nat)
    (R B : Nat) (r : Nat → Nat) (eligible : Nat → Prop)
    (hholes : holes.Nodup) (hB : 1 < B)
    (hgap : ∀ x ∈ holes, ∀ y ∈ holes, x < y → R.gcd (y-x) = 1)
    (pieces : ∀ g ∈ parts, 0 < value g ∧ value g ∣ R ∧
      g.1.Pairwise Nat.Coprime ∧ (∀ p ∈ g.1, B ≤ p ∧ p ∣ value g) ∧
      value g < B^(g.2+1))
    (complete : ∀ p, eligible p → ∃ g ∈ parts, p ∈ g.1)
    (large : (parts.map Prod.snd).sum < holes.length) :
    ∃ x ∈ holes, ∀ p, eligible p → x%p ≠ r p := by
  let P := (parts.map Prod.fst).flatten
  have memP : ∀ p, p ∈ P ↔ ∃ g ∈ parts, p ∈ g.1 := by
    intro p
    constructor
    · intro hp
      obtain ⟨l,hl,hpl⟩ := List.mem_flatten.mp hp
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
      exact ⟨g,hg,hpl⟩
    · rintro ⟨g,hg,hpg⟩
      exact List.mem_flatten.mpr ⟨g.1,List.mem_map.mpr ⟨g,hg,rfl⟩,hpg⟩
  have divs : ∀ p ∈ P, 1 < p ∧ p ∣ R := by
    intro p hp
    obtain ⟨g,hg,hpg⟩ := (memP p).mp hp
    obtain ⟨_,hroot,_,hps,_⟩ := pieces g hg
    exact ⟨Nat.lt_of_lt_of_le hB (hps p hpg).1,Nat.dvd_trans (hps p hpg).2 hroot⟩
  have budget : P.length ≤ (parts.map Prod.snd).sum := by
    apply grouped_budget
    intro g hg
    obtain ⟨hpos,_,hpr,hps,hmax⟩ := pieces g hg
    exact component_budget g.1 hpos (Nat.zero_lt_of_lt hB) hpr
      (fun p hp => (hps p hp).2) (fun p hp => (hps p hp).1) hmax
  obtain ⟨x,hx,bad⟩ := exists_escape holes P R _ r hholes hgap divs budget large
  exact ⟨x,hx,fun p hp => bad p ((memP p).mpr (complete p hp))⟩

end A154258.CofactorLists

#print axioms A154258.CofactorLists.escape_from_components
