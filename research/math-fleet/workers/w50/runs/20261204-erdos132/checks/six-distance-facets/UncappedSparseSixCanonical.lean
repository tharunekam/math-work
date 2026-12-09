import NoSparseSixPhysical
import UncappedSparsePalette
import UncappedExtendedJoins
import UncappedSevenPhysical
import UncappedEightPhysical
import UncappedElevenPhysicalEndgame

namespace Erdos132.SixPinMeasurements
open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.DirectSixNormalization (Catalogue Normal)
open Erdos132.SixPinExcluded (Every columnDenied joinDenied)
open Erdos132.SixPinRules (SingleBank)
open Erdos132.SixPinPairCensus (Census)
open Erdos132.SixPinClique (Bank colors fill five_reachable)
open Erdos132.UncappedEleven (extended extended_stars extended_colour extended_distances)
open OMA.S_erdos_132 (rareDistances)

structure FullSixRoot (i w : Nat) where
  root : Registered w
  starAgreement : root.singles.accepted=root.pairs.bank.stars
  layout : root.singles.valid=true
  coverage : root.singles.exhausts=true
  joins : root.pairs.valid=true
  singleDenied : Every columnDenied root.singles.columns
  pairDenied : Every joinDenied root.pairs.groups
  witnesses : List Erdos132.UncappedStarBound.Witness
  oneBound : Erdos132.UncappedStarBound.checked root.pairs.bank.base witnesses=true
  twoBound : Erdos132.UncappedPairBound.checked root.pairs.bank i=true
  endgame : Erdos132.UncappedEleven.checked (extended i root.pairs.bank)=true

private theorem one_code (f : Fin 5 → Nat) {t : Nat} (h : t∈[f 0,f 1,f 2,f 3,f 4]) :
    ∃ a,f a=t := by
  change t∈(List.finRange 5).map f at h
  obtain ⟨a,_,eq⟩:=List.mem_map.mp h
  exact ⟨a,eq⟩

theorem Chart.rare_of_six_registration {A} {i w : Nat} (q : Chart A) (size : A.card=11)
    (full : FullSixRoot i w) (fit : q.matches full.root.pairs.bank) (order : StrictMono q.starCode)
    (seven : ∀B⊆A,B.card=7 → 5≤(spectrum B).card) : 2≤(rareDistances A).card := by
  let b:=full.root.pairs.bank
  let f:=q.starCode
  have admitted (a : Fin 5) : f a∈b.stars := by
    rw [show b.stars=full.root.singles.accepted from full.starAgreement.symm]
    apply SingleBank.accepts_physical full.layout full.coverage
      (Erdos132.SixPinExcluded.all_rules full.singleDenied) (Erdos132.PhysicalSixSpokes.small _)
      (q.uncapped_single_eligible b fit full.root.singles full.root.sameHues a full.witnesses full.oneBound seven)
    rw [full.root.sameWord]
    exact q.one_site_model b fit a
  have ordered : f 0<f 1 ∧ f 1<f 2 ∧ f 2<f 3 ∧ f 3<f 4 :=
    ⟨order (by decide),order (by decide),order (by decide),order (by decide)⟩
  refine q.rare_of_reached size (extended i b) (fill (f 0) (f 1) (f 2) (f 3) (f 4) q.joinHue) ?_ full.endgame ?_
  · apply five_reachable _ _ _ _ _ _ _ ordered
    · intro s hs
      obtain ⟨a,rfl⟩:=one_code f hs
      rw [extended_stars]
      exact admitted a
    · intro s hs t ht less
      obtain ⟨a,rfl⟩:=one_code f hs
      obtain ⟨c,rfl⟩:=one_code f ht
      have ac : a<c:=order.lt_iff_lt.mp less
      change q.joinHue (q.starCode a) (q.starCode c)∈_
      rw [q.join_read order.injective]
      apply extended_colour
      rcases q.uncapped_pair_eligible b i fit full.twoBound a c ac less (admitted a) (admitted c) seven with ordinary|extra
      · exact Or.inl (Census.accepts_physical full.joins (Erdos132.SixPinExcluded.all_bans full.pairDenied)
          (admitted a) (admitted c) less (q.label _ _).isLt ordinary (q.two_site_model b fit a c (ne_of_lt ac)))
      · exact Or.inr extra
  · rw [extended_distances]
    exact q.full_labels b fit order.injective

theorem rare_at_sparse_six (c4 c5 c6 : Catalogue) (four : Normal c4 4 0)
    (five : ∀i<c4.positiveCount,Normal c5 5 (c4.positiveWord i))
    (six : ∀i<c5.positiveCount,Normal c6 6 (c5.positiveWord i))
    (registered : ∀r<c6.positiveCount,Nonempty (FullSixRoot r (c6.positiveWord r)))
    {A B : Finset Plane} (size : A.card=11) (sparse : (spectrum A).card≤5)
    (seven : ∀C⊆A,C.card=7 → 5≤(spectrum C).card)
    (sub : B⊆A) (nr : B.card=6) (few : (spectrum B).card≤4) : 2≤(rareDistances A).card := by
  obtain ⟨pal⟩:=split_exists_le_five sub sparse few
  obtain ⟨r,hr,⟨d⟩⟩:=Erdos132.DirectSixNormalization.six_points c4 c5 c6 four five six B nr
    pal.squared pal.squared_inj pal.squared_ne pal.distances
  obtain ⟨g⟩:=registered r hr
  obtain ⟨q,same,fit⟩:=chart_from_drawing sub size nr pal d g.root
  obtain ⟨e,order⟩:=q.sortable (same.symm ▸ few)
  exact (q.reorder e).rare_of_six_registration size g (q.pins_reorder e _ fit) order seven

end Erdos132.SixPinMeasurements
#print axioms Erdos132.SixPinMeasurements.Chart.rare_of_six_registration
#print axioms Erdos132.SixPinMeasurements.rare_at_sparse_six
