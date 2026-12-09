import UncappedSevenRegistryEndgame
import UncappedHeavyGeometry
import UncappedSparsePalette

namespace Erdos132.SevenPinGeometry
open Finset Erdos132.SixPinMeasurements Erdos132.UncappedObserverRegistration
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.UncappedHeavyCover (Book GoodKeys coverHue Linked population spokesOf)
open Erdos132.SixPinRules (spoke)
open Erdos132.DirectSixNormalization (Catalogue Normal)
open OMA.S_erdos_132 (rareDistances)

structure FirstStarControl (w : Nat) (root : Registered w) (b : UncappedObserverRegistration.Bank) where
  denied : Book
  exceptions : List Nat
  keys : List Nat
  checked : GoodKeys denied exceptions keys
  covers : ∀h,h<5 → coverHue root.context.bank.original keys h=true
  links : ∀i c,denied.lookup i=some c → Linked w c
  width : ∀v∈exceptions,v<78125
  light : ∀s∈root.context.bank.stars,s∈b.initial
  heavy : ∀s∈exceptions,s∈b.initial

theorem population_spoke (s h : Nat) :
    population (spokesOf s) h=((List.range 7).map (spoke s)).count h := by
  rw [List.count_eq_countP,List.countP_map]
  unfold population
  rw [←List.countP_eq_length_filter]
  apply List.countP_congr
  intro i _
  simp only [Function.comp_apply,beq_iff_eq,decide_eq_true_eq,spokesOf,Erdos132.UncappedHeavyCover.digit,spoke]

theorem initial_of_signed_stars {A} (q : Chart A) {w : Nat} (root : Registered w) (formed : Form q w)
    (b : UncappedObserverRegistration.Bank) (control : FirstStarControl w root b) (a : Fin 4) :
    code q a∈b.initial := by
  let s:=code q a
  have short : s<78125 := encoded_small _
  have real:=single_model q formed a
  rcases Bool.eq_false_or_eq_true (root.stars.light s) with dark|light
  · have heavy : ∃h : Fin 5,14≤root.context.bank.original.count h.val+population (spokesOf s) h.val := by
      by_contra bad
      have allLight : root.stars.light s=true := by
        unfold Erdos132.PinReducer.Bank.light
        rw [root.order,root.old]
        apply List.all_eq_true.mpr
        intro i hi
        let h : Fin 5:=⟨i,List.mem_range.mp hi⟩
        have low : ¬14≤root.context.bank.original.count i+population (spokesOf s) i :=
          fun high=>bad ⟨h,high⟩
        rw [population_spoke] at low
        apply decide_eq_true
        rw [List.count_append]
        omega
      rw [dark] at allLight
      cases allLight
    obtain ⟨h,amount⟩:=heavy
    apply control.heavy s
    exact Erdos132.UncappedHeavyCover.retain_raw control.denied control.exceptions
      root.context.bank.original control.keys h.isLt control.checked (control.covers h h.isLt)
      amount real control.links short control.width
  · exact control.light s (root.keep s short light real)

structure FullSevenRoot (w : Nat) where
  root : Registered w
  table : UncappedObserverRegistration.Bank
  grade : GradedObserverBank w root.context.bank.original table
  incoming : FirstStarControl w root table

theorem rare_at_sparse_seven (c4 c5 c6 c7 : Catalogue) (four : Normal c4 4 0)
    (five : ∀i<c4.positiveCount,Normal c5 5 (c4.positiveWord i))
    (six : ∀i<c5.positiveCount,Normal c6 6 (c5.positiveWord i))
    (seven : ∀i<c6.positiveCount,Normal c7 7 (c6.positiveWord i))
    (registered : ∀r<c7.positiveCount,Nonempty (FullSevenRoot (c7.positiveWord r)))
    {A B : Finset Plane} (size : A.card=11) (sparse : (spectrum A).card≤5)
    (sub : B⊆A) (nr : B.card=7) (few : (spectrum B).card≤4) : 2≤(rareDistances A).card := by
  obtain ⟨pal⟩:=split_exists_le_five sub sparse few
  obtain ⟨i,hi,⟨d⟩⟩:=Erdos132.SevenNormalization.seven_points c4 c5 c6 c7 four five six seven
    B nr pal.squared pal.squared_inj pal.squared_ne pal.distances
  obtain ⟨g⟩:=registered i hi
  obtain ⟨q,same,formed⟩:=chart_from_seven sub size nr pal d g.root.width
  exact rare_of_graded_observers q size g.root formed (same.symm ▸ nr) (same.symm ▸ few)
    g.table g.grade (initial_of_signed_stars q g.root formed g.table g.incoming)

end Erdos132.SevenPinGeometry
#print axioms Erdos132.SevenPinGeometry.rare_at_sparse_seven
