import E19NineParent
import E19RegisteredFresh
import E19PrunedLowRanks
import E19PrunedMiddle
import E19PrunedNinePhysical

namespace E19PrunedFreshH3
open E19CensusOrder E19SurvivorSafety E19PaletteTransport E19RegisteredFresh

private theorem nodup_suffix {future old : List Nat} (nd : (future ++ old).Nodup) : old.Nodup := by
  induction future with
  | nil => exact nd
  | cons h tail ih => exact ih (List.nodup_cons.mp nd).2

theorem high {rows : List Nat} (geo : Geometry rows) (rank : rows.length = 10 ∨ rows.length = 11) :
    Restorable rows := by
  obtain ⟨future,old,perm,nine,prior,full,nd,matching⟩ := E19NineParent.decompose geo rank
  rcases E19PrunedNinePhysical.original old prior (nodup_suffix nd) nine with safe | ⟨model,code,iso,covered⟩
  · exact E19RegisteredFresh.five perm (safe future full)
  · exact E19RegisteredFresh.parent perm matching iso covered

theorem six_to_eleven (rows : List Nat) (geo : Geometry rows)
    (lower : 6 ≤ rows.length) (upper : rows.length ≤ 11) : Restorable rows := by
  by_cases last : rows.length = 10 ∨ rows.length = 11
  · exact high geo last
  · obtain ⟨ordered,perm,legal⟩ := arrange geo
    have nd := perm.nodup geo.distinct
    have sizes := perm.length_eq
    have ranks : ordered.length = 6 ∨ ordered.length = 7 ∨ ordered.length = 8 ∨ ordered.length = 9 := by omega
    apply Or.inl
    apply E19PrunedH3Assembly.transport (equivalent_of_perm perm)
    rcases ranks with six | seven | eight | nine
    · exact E19PrunedLowRanks.six ordered legal nd six
    · exact E19PrunedLowRanks.seven ordered legal nd seven
    · exact E19PrunedMiddle.eight ordered legal nd eight
    · exact E19PrunedMiddle.nine ordered legal nd nine

theorem restore : ∀ rows, Geometry rows → Restorable rows :=
  E19RegisteredFresh.six_through_eleven six_to_eleven

theorem registered : E19RegisteredPalette.H3 := E19RegisteredFresh.exact_H3 restore

end E19PrunedFreshH3
#print axioms E19PrunedFreshH3.high
#print axioms E19PrunedFreshH3.six_to_eleven
#print axioms E19PrunedFreshH3.restore
#print axioms E19PrunedFreshH3.registered
