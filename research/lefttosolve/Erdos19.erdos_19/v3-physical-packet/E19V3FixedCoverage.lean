import E19V3GeneralSix

namespace E19V3FixedCoverage
open E19ProceduralCensus E19CensusInduction E19CensusAdvance
open E19Unordered E19PaletteTransport E19V3HintData E19V3FixedBanks

def Represents (b : Pool) (original : Family) : Prop :=
  ∃ p ∈ b, Equivalent 12 original p

/-- The geometric gate supplies the transferred candidate. The packed
permutation and its address are independently checked by the fixed bank. -/
theorem lift {old : Family} {m : Nat} {parents : Pool} (eligible : Family → List Nat)
    (words : List Nat) (prior : Represents parents old)
    (transfer : ∀ p ∈ parents, Equivalent 12 old p →
      ∃ x ∈ eligible p, Equivalent 12 (m :: old) (x :: p)) :
    Represents (E19RefinedRowHints.step eligible parents words) (m :: old) := by
  obtain ⟨p,member,rel⟩ := prior
  obtain ⟨x,accept,matchRows⟩ := transfer p member rel
  obtain ⟨q,hq,edge⟩ := E19RefinedRowHints.covers eligible words member accept
  exact ⟨q,hq,E19Unordered.trans matchRows edge⟩

theorem lift_visit {old : Family} {m : Nat} {parents : Pool} (eligible : Family → List Nat)
    (words : List Nat) (prior : Represents parents old) (nd : old.Nodup)
    (legal : Legal (m :: old)) (packed : ∀ p ∈ parents, regular p = true)
    (gate : ∀ p ∈ parents, Equivalent 12 old p → ∀ x ∈ E19LayerWitness.candidates p,
      Equivalent 12 (m :: old) (x :: p) → x ∈ eligible p) :
    Represents (E19RefinedRowHints.step eligible parents words) (m :: old) := by
  apply lift eligible words prior
  intro p hp iso
  obtain ⟨x,hx,matched⟩ := E19PrunedTail.visit iso nd legal (packed p hp)
  exact ⟨x,gate p hp iso x hx matched,matched⟩

theorem initial (eligible : Family → List Nat) (words : Nat → List Nat) :
    Represents (build eligible words 0) [] :=
  ⟨[],by simp [build],equivalent_of_perm (List.Perm.refl _)⟩

theorem next_triple {old : Family} {m k : Nat}
    (prior : Represents (build triples triplesWords k) old)
    (transfer : ∀ p ∈ build triples triplesWords k, Equivalent 12 old p →
      ∃ x ∈ triples p, Equivalent 12 (m :: old) (x :: p)) :
    Represents (build triples triplesWords (k+1)) (m :: old) :=
  lift triples (triplesWords k) prior transfer

theorem seventh {old : Family} {m : Nat} (prior : Represents tripleSix old)
    (transfer : ∀ p ∈ tripleSix, Equivalent 12 old p →
      ∃ x ∈ crossed p, Equivalent 12 (m :: old) (x :: p)) :
    Represents crossedSeven (m :: old) := lift crossed quad7Words prior transfer

theorem keep_ninth_parent {old : Family} (prior : Represents tripleEight old)
    (matching : ∀ p ∈ tripleEight, Equivalent 12 old p → hasThree p = false) :
    Represents ninthParents old := by
  obtain ⟨p,hp,iso⟩ := prior
  exact ⟨p,List.mem_filter.mpr ⟨hp,by simp [matching p hp iso]⟩,iso⟩

theorem ninth {old : Family} {m : Nat} (prior : Represents ninthParents old)
    (transfer : ∀ p ∈ ninthParents, Equivalent 12 old p →
      ∃ x ∈ noMatching p, Equivalent 12 (m :: old) (x :: p)) :
    Represents nonmatchingNine (m :: old) := lift noMatching nomatch9Words prior transfer

def regularity : Bool := E19V3GeneralSix.regularity &&
  (List.range 9).all (fun k => (build triples triplesWords k).all regular)

theorem triple_regular {k : Nat} (h : k < 9) {p : Family} (hp : p ∈ build triples triplesWords k)
    (pass : regularity = true) : regular p = true := by
  have pieces := Bool.and_eq_true_iff.mp pass
  exact List.all_eq_true.mp (List.all_eq_true.mp pieces.2 k (List.mem_range.mpr h)) p hp

theorem six_original (colors : Painted generalSix) (pass : regularity = true) :
    E19PartialChild.RankComplete 6 := E19V3GeneralSix.rankComplete (Bool.and_eq_true_iff.mp pass).1 colors

theorem paint {xs : Pool} {physical : Family} (h : Represents xs physical) (all : Painted xs) :
    ∃ q code, Equivalent 12 physical q ∧ E19Packed.good 12 (q,code) = true := by
  obtain ⟨model,member,iso⟩ := h
  obtain ⟨q,code,related,checked⟩ := all model member
  exact ⟨q,code,E19Unordered.trans iso related,checked⟩

end E19V3FixedCoverage
#print axioms E19V3FixedCoverage.lift
#print axioms E19V3FixedCoverage.keep_ninth_parent
#print axioms E19V3FixedCoverage.six_original
#print axioms E19V3FixedCoverage.paint
