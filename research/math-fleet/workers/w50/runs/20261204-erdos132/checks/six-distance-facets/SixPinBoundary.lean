import FiveOccupiedStars
import SixPinStarAcceptance
import SixPinPairPhysical

namespace Erdos132.SixPinBoundary

open Erdos132.PackedSubword (Realizes)
open Erdos132.SixPinRules (Model SingleBank)
open Erdos132.SixPinPairCensus (Census superword)
open Erdos132.SixPinClique (checked distances fill repeated_distance five_reachable)

/-- Combine the single-star, two-star and clique kernels on the five actual
extra sites. Every geometric hypothesis appears at the size of its observed
subword; the result is a concrete hue with at least fourteen pairs. -/
theorem five_extra_sites (single : SingleBank) (pairs : Census)
    (same : single.accepted=pairs.bank.stars)
    (singleOK : single.valid=true) (singleAll : single.exhausts=true)
    (pairOK : pairs.valid=true) (cliqueOK : checked pairs.bank=true)
    (singleExcluded : ∀g∈single.columns,∀r∈g.rules,∀ [NeZero r.palette],¬Realizes r.order r.palette r.word)
    (pairExcluded : ∀g∈pairs.groups,∀r∈g.bans,∀ [NeZero r.k],¬Realizes r.n r.k r.word)
    (a b c d e : Nat) (hue : Nat → Nat → Nat) (order : a<b ∧ b<c ∧ c<d ∧ d<e)
    (one : ∀s∈[a,b,c,d,e], s<15625 ∧ single.eligible s=true ∧ Model single.base s)
    (two : ∀s∈[a,b,c,d,e],∀t∈[a,b,c,d,e],s<t →
      hue s t<5 ∧ Erdos132.SixPinPairCensus.eligible pairs.bank s t (hue s t)=true ∧
        Realizes 8 5 (superword pairs.bank s t (hue s t))) :
    ∃ label<5,14≤(distances pairs.bank (fill a b c d e hue)).count label := by
  have admitted (s : Nat) (hs : s∈[a,b,c,d,e]) : s∈pairs.bank.stars := by
    rw [←same]
    obtain ⟨small,eligible,actual⟩:=one s hs
    exact SingleBank.accepts_physical singleOK singleAll singleExcluded small eligible actual
  apply repeated_distance cliqueOK
  apply five_reachable _ _ _ _ _ _ _ order admitted
  intro s hs t ht lt
  obtain ⟨small,eligible,actual⟩:=two s hs t ht lt
  exact Census.accepts_physical pairOK pairExcluded (admitted s hs) (admitted t ht) lt small eligible actual

end Erdos132.SixPinBoundary
#print axioms Erdos132.SixPinBoundary.five_extra_sites
