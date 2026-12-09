import UncappedSevenFinish
import UncappedElevenPhysicalEndgame
import NoSparseSevenPhysical
import Mathlib.Data.List.Perm.Basic

namespace Erdos132.SevenPinGeometry
open Finset Erdos132.SixPinMeasurements Erdos132.UncappedSevenFinish
open OMA.S_erdos_132 (rareDistances)

/-- Forward endpoints make this edge list independent of the order of the four star codes. -/
def chord (a b : Fin 4) : Fin 11 × Fin 11 :=
  (min (outside a) (outside b),max (outside a) (outside b))
def chords (a b c d : Fin 4) := [chord a b,chord a c,chord a d,chord b c,chord b d,chord c d]
def chordHue {A} (q : Chart A) (a b : Fin 4) : Nat :=
  (q.label (chord a b).1 (chord a b).2).val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem seven_all_edges : ∀a b c d : Fin 4,[a,b,c,d].Nodup →
    (visible a b c d++chords a b c d).Perm allEdges := by decide

theorem chart_chord {A} (q : Chart A) (a b : Fin 4) :
    chordHue q a b=(q.label (outside a) (outside b)).val := by
  rcases le_total (outside a) (outside b) with h|h
  · simp [chordHue,chord,min_eq_left h,max_eq_right h]
  · simp only [chordHue,chord,min_eq_right h,max_eq_left h]
    rcases eq_or_ne (outside a) (outside b) with s|n
    · rw [s]
    · apply congrArg Fin.val
      apply q.value_injective
      rw [←q.measured _ _ n.symm,←q.measured _ _ n,dist_comm]

theorem observer_hues {A} (q : Chart A) {w : Nat} (root : Registered w) (given : Form q w)
    (a b c d : Fin 4) (separate : [a,b,c,d].Nodup) :
    (allHues root.context.bank.original ⟨code q a,code q b,chordHue q a b,[]⟩
      ⟨code q c,chordHue q a c,chordHue q b c⟩ ⟨code q d,chordHue q a d,chordHue q b d⟩
      (chordHue q c d)).Perm (q.hues allEdges) := by
  have raysRead (j : Fin 4) : rays (code q j)=q.hues (spokes j) := star_labels q j
  have append (u v : List (Fin 11 × Fin 11)) : q.hues (u++v)=q.hues u++q.hues v := List.map_append
  have read : allHues root.context.bank.original ⟨code q a,code q b,chordHue q a b,[]⟩
      ⟨code q c,chordHue q a c,chordHue q b c⟩ ⟨code q d,chordHue q a d,chordHue q b d⟩
      (chordHue q c d)=q.hues (visible a b c d++chords a b c d) := by
    simp only [allHues,old_labels q root given,raysRead,visible,append]
    rfl
  rw [read]
  exact (seven_all_edges a b c d separate).map _

theorem rare_of_observer_hues {A} (q : Chart A) (size : A.card=11) (v : List Nat)
    (seen : v.Perm (q.hues allEdges)) (positive : twoRare v=true) : 2≤(rareDistances A).card := by
  classical
  let rarer:=(List.range 5).filter (fun i=>decide (0<v.count i ∧ v.count i≤11))
  have unique : rarer.Nodup := List.nodup_range.filter _
  have room : 1<rarer.toFinset.card := by
    rw [List.toFinset_card_of_nodup unique]
    exact of_decide_eq_true positive
  obtain ⟨a,ha,b,hb,apart⟩:=one_lt_card.mp room
  have translate {i : Nat} (member : i∈rarer.toFinset) :
      ∃ z : Fin 5,z.val=i ∧ 0<q.fullHues.count z ∧ q.fullHues.count z≤11 := by
    obtain ⟨low,paid⟩:=List.mem_filter.mp (List.mem_toFinset.mp member)
    let z : Fin 5:=⟨i,List.mem_range.mp low⟩
    have amounts : 0<v.count i ∧ v.count i≤11 := of_decide_eq_true paid
    have eq : v.count i=q.fullHues.count z := (seen.count_eq i).trans (q.full_count_val z)
    exact ⟨z,rfl,eq ▸ amounts⟩
  obtain ⟨x,hx,px,fx⟩:=translate ha
  obtain ⟨y,hy,py,fy⟩:=translate hb
  exact q.two_rare_of_counts size (fun eq=>apart (hx.symm.trans ((congrArg Fin.val eq).trans hy))) px fx py fy

end Erdos132.SevenPinGeometry
#print axioms Erdos132.SevenPinGeometry.observer_hues
#print axioms Erdos132.SevenPinGeometry.rare_of_observer_hues
