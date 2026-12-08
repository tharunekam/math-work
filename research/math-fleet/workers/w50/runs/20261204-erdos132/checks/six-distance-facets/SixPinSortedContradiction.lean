import SixPinChartEligibility
import SixPinExcluded

namespace Erdos132.SixPinMeasurements

open Erdos132.SixPinExcluded (LocalBound)
open Erdos132.SixPinRules (SingleBank)
open Erdos132.SixPinPairCensus (Census baseWord)
open Erdos132.SixPinClique (Bank distances fill)
open Erdos132.ScarceColourCover (spectrum)
open OMA.S_erdos_132 (pairMultiplicity)

def finalEdges : List (Fin 11 × Fin 11) :=
  [(6,7),(6,8),(7,8),(6,9),(7,9),(8,9),(6,10),(7,10),(8,10),(9,10)]

theorem full_edges : allEdges=pinEdges++
    (spokeEdges 0++spokeEdges 1++spokeEdges 2++spokeEdges 3++spokeEdges 4)++finalEdges := by decide

noncomputable def Chart.joinHue {A} (q : Chart A) (s t : Nat) : Nat :=
  (q.label (newSite (Function.invFun q.starCode s)) (newSite (Function.invFun q.starCode t))).val

theorem Chart.join_read {A} (q : Chart A) (injective : Function.Injective q.starCode)
    (a b : Fin 5) : q.joinHue (q.starCode a) (q.starCode b)=(q.label (newSite a) (newSite b)).val := by
  simp only [joinHue,Function.leftInverse_invFun injective a,Function.leftInverse_invFun injective b]

theorem Chart.full_labels {A} (q : Chart A) (base : Bank) (fit : q.matches base)
    (unique : Function.Injective q.starCode) :
    distances base (fill (q.starCode 0) (q.starCode 1) (q.starCode 2) (q.starCode 3)
      (q.starCode 4) q.joinHue)=q.hues allEdges := by
  have app (l r : List (Fin 11 × Fin 11)) : q.hues (l++r)=q.hues l++q.hues r := List.map_append
  have stars (i : Fin 5) :
      (List.range 6).map (fun j=>q.starCode i/5^j%5)=q.hues (spokeEdges i) := q.spoke_labels i
  rw [full_edges]
  simp only [distances,fill,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    q.pin_labels base fit,stars,app,q.join_read unique]
  all_goals rfl

private theorem code_member (f : Fin 5 → Nat) {t : Nat} (h : t∈[f 0,f 1,f 2,f 3,f 4]) :
    ∃ i,f i=t := by
  change t∈(List.finRange 5).map f at h
  obtain ⟨i,_,eq⟩:=List.mem_map.mp h
  exact ⟨i,eq⟩

/-- Whichever of the physical old-pin words has been selected, its certified
root cannot admit five further actual sites subject to the two observed
frequency bounds. No Gram or geometric projection hypotheses remain. -/
theorem Chart.reject_sorted {A} (q : Chart A) (single : SingleBank) (pairs : Census)
    (verified : LocalBound single pairs) (fit : q.matches pairs.bank)
    (oneBase : single.base=baseWord pairs.bank) (same : single.baseHues=pairs.bank.base)
    (sorted : StrictMono q.starCode)
    (seven : ∀B⊆A,B.card=7 → 5≤(spectrum B).card) (cap : ∀d,pairMultiplicity A d≤13) : False := by
  have strict : q.starCode 0<q.starCode 1 ∧ q.starCode 1<q.starCode 2 ∧
      q.starCode 2<q.starCode 3 ∧ q.starCode 3<q.starCode 4 :=
    ⟨sorted (by decide),sorted (by decide),sorted (by decide),sorted (by decide)⟩
  have signal:=verified (q.starCode 0) (q.starCode 1) (q.starCode 2) (q.starCode 3)
    (q.starCode 4) q.joinHue strict
  obtain ⟨l,hl,heavy⟩:=signal (by
    intro s hs
    obtain ⟨a,rfl⟩:=code_member q.starCode hs
    refine ⟨Erdos132.PhysicalSixSpokes.small _,q.single_eligible pairs.bank fit single same a seven cap,?_⟩
    rw [oneBase]
    exact q.one_site_model pairs.bank fit a) (by
    intro s hs t ht lt
    obtain ⟨a,rfl⟩:=code_member q.starCode hs
    obtain ⟨b,rfl⟩:=code_member q.starCode ht
    have ab : a<b := sorted.lt_iff_lt.mp lt
    rw [q.join_read sorted.injective]
    exact ⟨(q.label _ _).isLt,q.pair_eligible pairs.bank fit a b ab seven cap,
      q.two_site_model pairs.bank fit a b (ne_of_lt ab)⟩)
  rw [q.full_labels pairs.bank fit sorted.injective] at heavy
  have light:=(q.nat_count_le allEdges distinct_edges increasing_edges ⟨l,hl⟩).trans (cap _)
  omega

end Erdos132.SixPinMeasurements
#print axioms Erdos132.SixPinMeasurements.full_edges
#print axioms Erdos132.SixPinMeasurements.Chart.join_read
#print axioms Erdos132.SixPinMeasurements.Chart.full_labels
#print axioms Erdos132.SixPinMeasurements.Chart.reject_sorted
