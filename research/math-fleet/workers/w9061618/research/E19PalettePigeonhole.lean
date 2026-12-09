import E19PaletteTransport
import E19CensusOrder

namespace E19PalettePigeonhole

/-- A positive palette of size at least the number of entries separates all
distinct listed masks. Repeated entries and values outside the list are allowed. -/
theorem separate {k : Nat} (positive : 0 < k) (rows : List Nat) (short : rows.length ≤ k) :
    ∃ c : Nat → Fin k, ∀ m ∈ rows, ∀ n ∈ rows, m ≠ n → c m ≠ c n := by
  classical
  let index (m : Nat) := if hm : m ∈ rows then Classical.choose (List.getElem_of_mem hm) else 0
  have spec (m : Nat) (hm : m ∈ rows) :
      ∃ hi : index m < rows.length, rows[index m]'hi = m := by
    dsimp only [index]
    rw [dif_pos hm]
    exact Classical.choose_spec (List.getElem_of_mem hm)
  refine ⟨fun m => ⟨index m % k,Nat.mod_lt _ positive⟩,?_⟩
  intro m hm n hn diff sameColor
  obtain ⟨mi,mm⟩ := spec m hm
  obtain ⟨ni,nn⟩ := spec n hn
  have same := congrArg Fin.val sameColor
  change index m % k = index n % k at same
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le mi short),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ni short)] at same
  have left : rows[index m]? = some m := by rw [List.getElem?_eq_getElem mi,mm]
  have right : rows[index n]? = some n := by rw [List.getElem?_eq_getElem ni,nn]
  exact diff (Option.some.inj (left.symm.trans
    ((congrArg (fun i : Nat => rows[i]?) same).trans right)))

theorem short_classified (rows : List Nat) (short : rows.length ≤ 5) :
    E19PaletteTransport.Classified rows := by
  obtain ⟨c,all⟩ := separate (k := 5) (by decide) rows short
  exact Or.inr (Or.inl ⟨c,fun m hm n hn diff _ => all m hm n hn diff⟩)

/-- Six through eleven are the only ranks requiring geometric or palette certificates. -/
theorem only_six_through_eleven
    (cert : ∀ rows, E19CensusOrder.Geometry rows → 6 ≤ rows.length → rows.length ≤ 11 →
      E19PaletteTransport.Classified rows) (rows : List Nat) (geo : E19CensusOrder.Geometry rows) :
    E19PaletteTransport.Classified rows := by
  by_cases short : rows.length ≤ 5
  · exact short_classified rows short
  · obtain ⟨ordered,p,legal⟩ := E19CensusOrder.arrange geo
    have cap : rows.length ≤ 11 := by
      rw [p.length_eq]
      exact E19CensusBound.length_le_eleven legal
    exact cert rows geo (by omega) cap

end E19PalettePigeonhole
#print axioms E19PalettePigeonhole.separate
#print axioms E19PalettePigeonhole.short_classified
#print axioms E19PalettePigeonhole.only_six_through_eleven
