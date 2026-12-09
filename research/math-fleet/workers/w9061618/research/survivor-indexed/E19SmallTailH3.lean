import E19SmallTail

namespace E19SmallTailH3
open E19SmallTail E19TripleParents E19RestrictedCensus E19TrimmedH3
open E19ProceduralCensus E19CensusOrder E19CensusInduction E19RegisteredFresh

private theorem triples_sorted {rows : Family} (all : Triples rows) :
    rows.Pairwise (fun a b => card b ≤ card a) := by
  induction rows with
  | nil => exact List.Pairwise.nil
  | cons h t ih =>
    apply List.pairwise_cons.mpr
    constructor
    · intro m hm
      exact Nat.le_of_eq ((all m (.tail _ hm)).trans (all h List.mem_cons_self).symm)
    · exact ih (fun m hm => all m (.tail _ hm))

private theorem target {old : Family} (eight : passed onlyThree 8=true)
    (checked : E19MatchingPatterns.audit=true) (geo : Geometry old) (h : Target old) :
    Certified old := by
  rcases h with ⟨size,triples⟩ | ⟨size,triples,noMatching⟩ | ⟨q,t,rfl,six,quad,triples,crossing⟩
  · exact certify eight old (ordered_legal geo (triples_sorted triples)) geo.distinct size
      (triple_eligible triples)
  · cases old with
    | nil => simp at size
    | cons m t =>
      have rank : t.length=8 := by simp only [List.length_cons] at size;omega
      exact E19MatchingPatterns.ninth eight checked (ordered_legal geo (triples_sorted triples))
        geo.distinct rank triples noMatching
  · have order : (q::t).Pairwise (fun a b => card b≤card a) := by
      apply List.pairwise_cons.mpr
      refine ⟨?_,triples_sorted triples⟩
      intro m hm
      change (E19AutomaticExtension.points m).length ≤ card q
      rw [triples m hm,quad]
      decide
    exact E19MatchingPatterns.seventh eight checked (ordered_legal geo order) geo.distinct six
      quad triples crossing

def verified : Bool :=
  passed anySize 6 && (passed onlyThree 8 && E19MatchingPatterns.audit)

theorem restorable (ok : verified=true) : ∀ rows, Geometry rows → Restorable rows := by
  obtain ⟨base,later⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨eight,checked⟩:=Bool.and_eq_true_iff.mp later
  apply E19RegisteredFresh.six_through_eleven
  intro rows geo low high
  by_cases small : rows.length≤9
  · exact up_to_nine base eight geo low small
  have rank : rows.length=10 ∨ rows.length=11 := by omega
  obtain ⟨future,old,perm,matching,leaf⟩:=E19SmallTail.split geo rank
  obtain ⟨model,code,iso,good⟩:=target eight checked (geoSuffix (future:=future) (geo.perm perm)) leaf
  exact E19RegisteredFresh.parent perm matching iso good

end E19SmallTailH3
#print axioms E19SmallTailH3.restorable
