import RareDiameterTwelve
import NineTenComplete
import FieldMaximumCore
import AngularChordMultiplicity
import EvenDiameterExtension

namespace Erdos132.TwelveReduction
open Finset Erdos132.PlanarGram (Plane)
open Erdos132.FieldTables (MaximumAvoiding avoids)
open Erdos132.DiameterIndependentHalf (Upper)
open Erdos132.TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

private theorem ten_lower {A : Finset Plane} (big : 10≤A.card) : 5≤(spectrum A).card := by
  obtain ⟨T,sub,sz⟩ := Finset.exists_subset_card_eq big
  exact (Erdos132.NineTenComplete.nine_and_ten.2 T sz).1.trans
    (card_le_card (Erdos132.NearConvex.spectrum_mono sub))

private theorem safe_spectrum {A B : Finset Plane} {D : ℝ} (sub : B⊆A) (avoid : avoids B D) :
    spectrum B⊆(spectrum A).erase D := by
  intro d hd
  refine mem_erase.mpr ⟨?_,Erdos132.NearConvex.spectrum_mono sub hd⟩
  obtain ⟨⟨x,y⟩,mem,e⟩ := mem_image.mp hd
  obtain ⟨xB,yB,ne⟩ := mem_offDiag.mp mem
  exact fun same => avoid x xB y yB ne (e.trans same)

/-- The five-colour alternative has an eight- or nine-site maximum four-colour core.
In the six-colour alternative every short distance occurs exactly thirteen times,
and erasing one endpoint of the unique diameter leaves eleven sites and five colours. -/
theorem dichotomy (A : Finset Plane) (size : A.card=12) {D : ℝ}
    (used : D∈spectrum A) (pos : 0<D) (upper : Upper A D)
    (scarce : (rareDistances A).card≤1) :
    ((spectrum A).card=5 ∧ ∃ B,MaximumAvoiding A B D ∧
      (B.card=8 ∨ B.card=9) ∧ (spectrum B).card≤4) ∨
    ((spectrum A).card=6 ∧ pairMultiplicity A D=1 ∧
      (∀d∈(spectrum A).erase D,pairMultiplicity A d=13) ∧
      ∃u∈A,(A.erase u).card=11 ∧ spectrum (A.erase u)=(spectrum A).erase D) := by
  classical
  have low := ten_lower (A:=A) (by omega)
  have high := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change (spectrum A).card<(rareDistances A).card+A.card/2 at high
  have positive := Erdos132.CollinearRare.realized_pos used
  have dRare : D∈rareDistances A := mem_filter.mpr
    ⟨used,positive,Erdos132.OddDiameterExceptions.diameter_cap upper⟩
  by_cases five : (spectrum A).card=5
  · obtain ⟨seed,sa,ss,safer⟩ := Erdos132.RareDiameterAvoidance.eight_of_twelve A size D pos upper scarce
    obtain ⟨B,best,lb⟩ := Erdos132.FieldTables.maximum_avoiding A seed D sa safer
    have sub := safe_spectrum best.1 best.2.1
    have palette := card_le_card sub
    rw [card_erase_of_mem used,five] at palette
    have small : B.card<10 := by
      by_contra! large
      have atLeast := ten_lower large
      omega
    exact Or.inl ⟨five,B,best,by omega,by omega⟩
  · have six : (spectrum A).card=6 := by omega
    obtain ⟨e,eIn,small⟩ := Erdos132.AngularChordMultiplicity.singleton_of_tight
      (A:=A) (m:=6) (by decide) size six scarce
    have er : e∈rareDistances A := mem_filter.mpr
      ⟨eIn,Erdos132.CollinearRare.realized_pos eIn,by omega⟩
    have same := card_le_one.mp scarce e er D dRare
    subst e
    have once : pairMultiplicity A D=1 := by omega
    have popular (d : ℝ) (hd : d∈(spectrum A).erase D) : 13≤pairMultiplicity A d := by
      obtain ⟨ne,old⟩ := mem_erase.mp hd
      by_contra! few
      have r : d∈rareDistances A := mem_filter.mpr
        ⟨old,Erdos132.CollinearRare.realized_pos old,by omega⟩
      exact ne (card_le_one.mp scarce d r D dRare)
    have mass := Erdos132.EvenDiameterExtension.mass A
    change 2*(∑d∈spectrum A,pairMultiplicity A d)=A.card*(A.card-1) at mass
    rw [size] at mass
    have outer := sum_erase_add (spectrum A) (pairMultiplicity A) used
    have countShort : ((spectrum A).erase D).card=5 := by rw [card_erase_of_mem used,six]
    have exactShort (d : ℝ) (hd : d∈(spectrum A).erase D) : pairMultiplicity A d=13 := by
      have rest : (∑_e∈((spectrum A).erase D).erase d,13) ≤
          ∑e∈((spectrum A).erase D).erase d,pairMultiplicity A e :=
        sum_le_sum (fun _ h => popular _ (mem_erase.mp h).2)
      simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hd,countShort] at rest
      have split := sum_erase_add ((spectrum A).erase D) (pairMultiplicity A) hd
      have minCount := popular d hd
      omega
    obtain ⟨u,ua,missing⟩ := Erdos132.NearConvex.singleton_erase used small
    have newSize : (A.erase u).card=11 := by rw [card_erase_of_mem ua,size]
    have sub : spectrum (A.erase u)⊆(spectrum A).erase D := by
      intro d old
      refine mem_erase.mpr ⟨fun eq => missing (eq ▸ old),?_⟩
      exact Erdos132.NearConvex.spectrum_mono (erase_subset u A) old
    have enough := ten_lower (A:=A.erase u) (by omega)
    exact Or.inr ⟨six,once,exactShort,u,ua,newSize,eq_of_subset_of_card_le sub (by omega)⟩

end Erdos132.TwelveReduction
#print axioms Erdos132.TwelveReduction.dichotomy
