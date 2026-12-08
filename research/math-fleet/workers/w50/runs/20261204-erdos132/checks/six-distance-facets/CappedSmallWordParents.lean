import CappedWordTransfer

namespace Erdos132.CappedSmallParents
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.SixColourFacets (words11 words13)
open Erdos132.CyclicSmallWords (bare11 bareRim11 bare_covers regular_eleven
  word13 rim13 thirteen_covers regular_thirteen)
open Erdos132.EndpointDeletions (complexChart regularImage no_unique_at_regular_boundary)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

def five11 : List String := words11.filter (fun w => !(w.contains '5'))

def eitherRegularOrHeavy (n cap : Nat) (root w : String) : Bool :=
  decide (w=root) || (List.range 6).any (fun c => decide (2*(cap+1)≤(directed n w c).card))

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem eleven_checked : five11.all (eitherRegularOrHeavy 11 13 bare11)=true := by decide

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem thirteen_checked : words13.all (eitherRegularOrHeavy 13 15 word13)=true := by decide

private theorem root_of_capped {A : Finset Plane} {n k : Nat} {w root : String} {ws : List String}
    (model : RealizedWord A n w) (checked : ws.all (eitherRegularOrHeavy n k root)=true)
    (listed : w∈ws) (cap : ∀ e∈spectrum A, pairMultiplicity A e≤k) : w=root := by
  by_contra h
  have result := List.all_eq_true.mp checked w listed
  have found : ∃ c∈List.range 6, 2*(k+1)≤(directed n w c).card := by
    simpa [eitherRegularOrHeavy,h,List.any_eq_true] using result
  obtain ⟨c,_,large⟩ := found
  have high := count_lower model c
  have low := cap _ (realized model c (by omega))
  omega

theorem regular_eleven_model {A : Finset Plane} (model : RealizedWord A 11 bare11) : regularImage 11 A := by
  obtain ⟨C,W,q,nonzero,period,nontrivial,shape⟩ := regular_eleven
    (fun a => complexChart (model.site a)) (complexChart.injective.comp model.site.injective)
    (fun c => (model.value c)^2) (chart_measured model)
  exact regular_of_prime_cycle model (by decide) bareRim11 bare_covers nonzero period nontrivial shape

theorem regular_thirteen_model {A : Finset Plane} (model : RealizedWord A 13 word13) : regularImage 13 A := by
  obtain ⟨C,W,q,nonzero,period,nontrivial,shape⟩ := regular_thirteen
    (fun a => complexChart (model.site a)) (complexChart.injective.comp model.site.injective)
    (fun c => (model.value c)^2) (chart_measured model)
  exact regular_of_prime_cycle model (by decide) rim13 thirteen_covers nonzero period nontrivial shape

theorem regular_of_capped_eleven {A : Finset Plane}
    (classified : ∃ w∈five11, Nonempty (RealizedWord A 11 w))
    (cap : ∀ e∈spectrum A, pairMultiplicity A e≤13) : regularImage 11 A := by
  obtain ⟨w,listed,⟨model⟩⟩ := classified
  have equal := root_of_capped model eleven_checked listed cap
  subst w
  exact regular_eleven_model model

theorem regular_of_capped_thirteen {A : Finset Plane}
    (classified : ∃ w∈words13, Nonempty (RealizedWord A 13 w))
    (cap : ∀ e∈spectrum A, pairMultiplicity A e≤15) : regularImage 13 A := by
  obtain ⟨w,listed,⟨model⟩⟩ := classified
  have equal := root_of_capped model thirteen_checked listed cap
  subst w
  exact regular_thirteen_model model

/-- At twelve sites and six realized distances, it suffices to classify only
the five-colour equality words on eleven sites; the endpoint geometry follows. -/
theorem twelve_six_from_words (A : Finset Plane) (size : A.card=12) (six : (spectrum A).card=6)
    (classification : ∀ B : Finset Plane, B.card=11 → (spectrum B).card≤5 →
      ∃ w∈five11, Nonempty (RealizedWord B 11 w)) : (rareDistances A).card≠1 := by
  classical
  intro singleton
  obtain ⟨d,only⟩ := Finset.card_eq_one.mp singleton
  apply no_unique_at_regular_boundary A 5 11 (by decide) (by omega) six
    (by rw [size]; decide) _ d only
  intro v hv few cap
  have size' : (A.erase v).card=11 := by rw [Finset.card_erase_of_mem hv,size]
  apply regular_of_capped_eleven (classification _ size' few)
  simpa [size] using cap

/-- The saturated fourteen-site case reduces to the three six-distance words
on thirteen sites, without a separate assumption about polygon congruence. -/
theorem fourteen_seven_from_words (A : Finset Plane) (size : A.card=14) (seven : (spectrum A).card=7)
    (classification : ∀ B : Finset Plane, B.card=13 → (spectrum B).card≤6 →
      ∃ w∈words13, Nonempty (RealizedWord B 13 w)) : (rareDistances A).card≠1 := by
  classical
  intro singleton
  obtain ⟨d,only⟩ := Finset.card_eq_one.mp singleton
  apply no_unique_at_regular_boundary A 6 13 (by decide) (by omega) seven
    (by rw [size]; decide) _ d only
  intro v hv few cap
  have size' : (A.erase v).card=13 := by rw [Finset.card_erase_of_mem hv,size]
  apply regular_of_capped_thirteen (classification _ size' few)
  simpa [size] using cap

end Erdos132.CappedSmallParents
#print axioms Erdos132.CappedSmallParents.eleven_checked
#print axioms Erdos132.CappedSmallParents.thirteen_checked
#print axioms Erdos132.CappedSmallParents.regular_eleven_model
#print axioms Erdos132.CappedSmallParents.regular_thirteen_model
#print axioms Erdos132.CappedSmallParents.regular_of_capped_eleven
#print axioms Erdos132.CappedSmallParents.regular_of_capped_thirteen
#print axioms Erdos132.CappedSmallParents.twelve_six_from_words
#print axioms Erdos132.CappedSmallParents.fourteen_seven_from_words
