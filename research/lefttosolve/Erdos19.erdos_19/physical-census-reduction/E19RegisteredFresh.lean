import E19RegisteredPalette
import E19PhysicalMatchingExtension
import E19PalettePigeonhole

namespace E19RegisteredFresh
open E19Certificate E19MappedFamily

def Restorable (rows : List Nat) : Prop :=
  E19PaletteTransport.Classified rows ∨
  ∃ future old model code, rows.Perm (future ++ old) ∧
    (∀ m ∈ future, ∀ n ∈ future, m ≠ n → m &&& n = 0) ∧
    E19Unordered.Equivalent 12 old model ∧ E19Packed.good 12 (model,code) = true

theorem five {rows future old : List Nat} (perm : rows.Perm (future ++ old))
    (paint : E19PaletteTransport.Colorable 5 (future ++ old)) : Restorable rows :=
  Or.inl (Or.inr (Or.inl (E19PaletteTransport.coloring_of_equivalent
    (E19PaletteTransport.equivalent_of_perm (w := 12) perm) paint)))

theorem parent {rows future old model : List Nat} {code : Nat}
    (perm : rows.Perm (future ++ old))
    (matching : ∀ m ∈ future, ∀ n ∈ future, m ≠ n → m &&& n = 0)
    (equiv : E19Unordered.Equivalent 12 old model)
    (ok : E19Packed.good 12 (model,code) = true) : Restorable rows :=
  Or.inr ⟨future,old,model,code,perm,matching,equiv,ok⟩

theorem decoded_perm {rows more : List Nat} (perm : rows.Perm more) : decoded rows = decoded more := by
  ext x
  exact (List.mem_toFinset.trans ((perm.map decode).mem_iff.trans List.mem_toFinset.symm))

/-- No geometry of rank above eleven needs a certificate, and all ranks
below six admit a direct five-color assignment. -/
theorem six_through_eleven
    (cert : ∀ rows, E19CensusOrder.Geometry rows → 6 ≤ rows.length → rows.length ≤ 11 →
      Restorable rows) (rows : List Nat) (geo : E19CensusOrder.Geometry rows) : Restorable rows := by
  by_cases short : rows.length ≤ 5
  · exact Or.inl (E19PalettePigeonhole.short_classified rows short)
  · obtain ⟨ordered,p,legal⟩ := E19CensusOrder.arrange geo
    have cap : rows.length ≤ 11 := by
      rw [p.length_eq]
      exact E19CensusBound.length_le_eleven legal
    exact cert rows geo (by omega) cap

/-- The exact registered finite-space conclusion accepts ordinary palette
classifications or a twelve-color certificate underneath a matching. -/
theorem exact_H3 (finish : ∀ rows, E19CensusOrder.Geometry rows → Restorable rows) :
    E19RegisteredPalette.H3 := by
  intro L minimum linear pairs _ many _ _ upper critical support
  apply E19ArbitraryHole.color_of_named_hole 13 L minimum linear pairs upper many support critical
  intro P clear upperP minP linP pairsP manyP supportP criticalP
  obtain ⟨rows,rep,geo⟩ := E19PhysicalCensus.geometry P clear upperP minP linP pairsP manyP
  rcases finish rows geo with classified | ⟨future,old,model,code,perm,matchRows,equiv,check⟩
  · exact E19PhysicalPalette.color_critical_of_classified rep geo.bounded supportP criticalP
      minP linP classified
  · exact E19PhysicalMatchingExtension.from_twelve (rep.trans (decoded_perm perm))
      minP linP matchRows equiv check

end E19RegisteredFresh
#print axioms E19RegisteredFresh.five
#print axioms E19RegisteredFresh.parent
#print axioms E19RegisteredFresh.decoded_perm
#print axioms E19RegisteredFresh.six_through_eleven
#print axioms E19RegisteredFresh.exact_H3
