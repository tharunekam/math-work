import UncappedMeasuredDenials
import UncappedTenObserverBudget
import UncappedSevenPhysicalEndgame

namespace Erdos132.SevenPinGeometry
open Erdos132.SixPinMeasurements (Chart)
open Erdos132.ScarceColourCover (spectrum)
open Erdos132.UncappedObserverRegistration
open OMA.S_erdos_132 (rareDistances)

theorem code_bound {A} (q : Chart A) (a : Fin 4) : code q a<131072 := by
  have small : code q a<78125 := encoded_small _
  omega

theorem unblocked_one {A} (q : Chart A) {w : Nat} (given : Form q w) (bank : UncappedObserverRegistration.Bank)
    (a b c : Fin 4) (distinct : [a,b,c].Nodup) (sound : checkedDenials 8 w bank.singleGram) :
    signed bank.singleGram (code q a)=false := by
  apply signed_impossible sound
  rw [←ignore_late8 w (code q a) (code q b) (code q c) (q.label (outside a) (outside b)).val
    (q.label (outside a) (outside c)).val (q.label (outside b) (outside c)).val]
  exact observer_realizes q given a b c distinct 8 (Or.inl rfl)

theorem unblocked_pair {A} (q : Chart A) {w : Nat} (given : Form q w) (bank : UncappedObserverRegistration.Bank)
    (a b c : Fin 4) (distinct : [a,b,c].Nodup) (sound : checkedDenials 9 w bank.pairGram) :
    signed bank.pairGram (edgeKey (code q a) (code q b) (chordHue q a b))=false := by
  rw [chart_chord]
  apply signed_impossible sound
  rw [decode_pair _ _ _ _ (code_bound q b) (q.label _ _).isLt,←ignore_late9 w (code q a)
    (code q b) (code q c) (q.label (outside a) (outside b)).val (q.label (outside a) (outside c)).val
    (q.label (outside b) (outside c)).val]
  exact observer_realizes q given a b c distinct 9 (Or.inr (Or.inl rfl))

theorem unblocked_triple {A} (q : Chart A) {w : Nat} (given : Form q w) (bank : UncappedObserverRegistration.Bank)
    (a b c : Fin 4) (distinct : [a,b,c].Nodup) (sound : checkedDenials 10 w bank.tripleGram) :
    signed bank.tripleGram (tripleKey (code q a) (code q b) (code q c)
      (chordHue q a b) (chordHue q a c) (chordHue q b c))=false := by
  simp only [chart_chord]
  apply signed_impossible sound
  rw [decode_triple _ _ _ _ _ _ _ (code_bound q b) (code_bound q c)
    (q.label _ _).isLt (q.label _ _).isLt (q.label _ _).isLt]
  exact observer_realizes q given a b c distinct 10 (Or.inr (Or.inr rfl))

theorem partial_labels {A} (q : Chart A) {w : Nat} (root : Registered w) (given : Form q w) (a b c : Fin 4) :
    partialHues root.context.bank.original (code q a) (code q b) (code q c)
      (chordHue q a b) (chordHue q a c) (chordHue q b c)=q.hues (tenEdges a b c) := by
  have rayRead (i : Fin 4) : Erdos132.UncappedSevenFinish.rays (code q i)=q.hues (spokes i) := star_labels q i
  have append (u v : List (Fin 11 × Fin 11)) : q.hues (u++v)=q.hues u++q.hues v := List.map_append
  simp only [partialHues,old_labels q root given,rayRead,tenEdges,append]
  rfl

structure GradedObserverBank (w : Nat) (base : List Nat) (b : UncappedObserverRegistration.Bank) : Prop where
  first : firstPass b=true
  pairs : ∀a∈b.stars,pairPass b a=true
  triples : ∀a∈b.stars,fromStar b a=true
  oneGram : checkedDenials 8 w b.singleGram
  twoGram : checkedDenials 9 w b.pairGram
  threeGram : checkedDenials 10 w b.tripleGram
  histograms : b.histograms.KeysHave Settled
  old : b.baseMass=massKey base
  rays : raysCorrect b=true
  finish : Erdos132.UncappedSevenFinish.graded base b.terminal b.terminal=true

/-- Every physical eight-, nine- and ten-site configuration is decided by actual signed
six-site obstructions or by the remaining ten-edge budget. The only geometry input still
exposed to the caller is the list of physically possible first stars. -/
theorem rare_of_graded_observers {A} (q : Chart A) (size : A.card=11) {w : Nat}
    (root : Registered w) (given : Form q w) (seven : (sevenPins q).card=7)
    (few : (spectrum (sevenPins q)).card≤4) (b : UncappedObserverRegistration.Bank)
    (grade : GradedObserverBank w root.context.bank.original b)
    (incoming : ∀ i,code q i∈b.initial) : 2≤(rareDistances A).card := by
  apply rare_of_three_observers q size root given seven few b.terminal grade.finish
  intro i j k ij jk
  have ne (a b : Fin 4) (asc : code q a<code q b) : a≠b := fun e=>by subst b;omega
  have i_j:=ne i j ij
  have j_k:=ne j k jk
  have i_k:=ne i k (ij.trans jk)
  have ijk : [i,j,k].Nodup := by simp [i_j,j_k,i_k]
  have jik : [j,i,k].Nodup := by simp [i_j.symm,j_k,i_k]
  have kij : [k,i,j].Nodup := by simp [i_j,j_k.symm,i_k.symm]
  have ikj : [i,k,j].Nodup := by simp [i_j,j_k.symm,i_k]
  have jki : [j,k,i].Nodup := by simp [i_j.symm,j_k,i_k.symm]
  have retained (a v w : Fin 4) (separate : [a,v,w].Nodup) :=
    UncappedObserverRegistration.first grade.first (incoming a) (unblocked_one q given b a v w separate grade.oneGram)
  have ha:=retained i j k ijk
  have hb:=retained j i k jik
  have hc:=retained k i j kij
  have edge (a v z : Fin 4) (apart : [a,v,z].Nodup) (asc : code q a<code q v)
      (aKept : code q a∈b.stars) (vKept : code q v∈b.stars) :=
    UncappedObserverRegistration.pair (grade.pairs _ aKept) vKept asc (q.label (chord a v).1 (chord a v).2).isLt
      (unblocked_pair q given b a v z apart grade.twoGram)
  have hit:=UncappedObserverRegistration.triple (grade.triples _ ha)
    (edge i j k ijk ij ha hb) (edge i k j ikj (ij.trans jk) ha hc) (edge j k i jki jk hb hc)
    jk (unblocked_triple q given b i j k ijk grade.threeGram)
  rcases hit with found|paid
  · exact Or.inr found
  · left
    apply rare_of_ten_budget q size i j k ijk
    let es:=tenEdges i j k
    have width : (q.hues es).length<64 := by
      change ((es.map _).length)<64
      rw [List.length_map]
      have eq:= (ten_forward i j k ijk).1
      change (tenEdges i j k).length<64
      omega
    have little : ∀ x∈q.hues es,x<5 := by
      intro x hx
      obtain ⟨p,_,rfl⟩:=List.mem_map.mp hx
      exact (q.label p.1 p.2).isLt
    have money:=physical_mass root.context.bank.original grade.old grade.rays _ _ _ _ _ _ ha hb hc
    rw [partial_labels q root given i j k] at money
    exact paid_exhausted grade.histograms _ _ _ _ _ _ paid (q.hues es) little width money

end Erdos132.SevenPinGeometry
#print axioms Erdos132.SevenPinGeometry.rare_of_graded_observers
