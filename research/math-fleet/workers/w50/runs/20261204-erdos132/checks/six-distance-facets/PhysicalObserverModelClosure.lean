import PhysicalObserverUnorderedColors
import PhysicalObserverGlobalRadius
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Function.Basic

namespace Erdos132.ObserverPatterns
open Erdos132.RoundedInterval
open Erdos132.ObserverInterval (stride Represents)
open Erdos132.ObserverCharts (Point dist2)

/-- No five distinct real observers can extend this seven-site coordinate
model when the six actual squared-length multiplicities on the original
twenty-one, thirty-five and ten pairs are all at most fifteen. -/
theorem excludes_five_actual (M : Model) (es : List Entry) (seeds : seedCharts M=true)
    (rows : rowCoverage M (es.map Entry.word)=true) (graph : noCappedFive M es=true)
    (p : Nat → Point) (q : Fin 5 → Point) (r : Nat → ℝ)
    (spokes : Fin 5 → Nat → Nat) (mutual : Fin 5 → Fin 5 → Nat) (unique : Function.Injective q)
    (coordinate : ∀ i,i<7 → Represents stride (site M i) (p i))
    (ranges : ∀ k,k<6 → Rep stride (radius (frame M) k) (r k))
    (colors : ∀ j i,i<7 → spokes j i<6)
    (seen : ∀ j i,i<7 → dist2 (q j) (p i)=r (spokes j i))
    (opposite : ∀ a b,mutual a b=mutual b a)
    (pairsMeasured : ∀ a b,a≠b → mutual a b<6 ∧ dist2 (q a) (q b)=r (mutual a b))
    (cap : ∀ c,c<6 → (pairs.map (pairHue M) ++
      arrangementLabels (fun j=>vertices.map (spokes j)) mutual (List.finRange 5) []).count c≤15) : False := by
  classical
  let F:=frame M
  let pool:=es.map (makeObserver F)
  let idList:=List.finRange 5
  let key:=fun j : Fin 5=>sevenWord (spokes j)
  have inj : Function.Injective key := by
    intro a b eq
    by_contra ne
    exact unequal_points_have_different_words M seeds p r (q a) (q b) (fun h=>ne (unique h))
      (spokes a) (spokes b) (colors a) (colors b) coordinate (seen a) (seen b) eq
  have idsDistinct : idList.Nodup := by decide
  have keysDistinct : (idList.map key).Nodup := List.Nodup.map inj idsDistinct
  have covered (w : Nat) (hw : w∈idList.map key) : w∈pool.map Observer.word := by
    obtain ⟨i,_,e⟩:=List.mem_map.mp hw
    have h:=all_observers_listed M (es.map Entry.word) seeds rows p (q i) r (spokes i)
      (colors i) coordinate ranges (seen i)
    rw [←e]
    simpa only [key,pool,List.map_map,Function.comp_def,makeObserver] using h
  obtain ⟨chosen,sub,perm⟩:=select_by_label Observer.word pool (idList.map key) keysDistinct covered
  let index:=fun a : Observer=>Function.invFun key a.word
  have inv (i : Fin 5) : Function.invFun key (key i)=i := Function.leftInverse_invFun inj i
  have order : (chosen.map index).Perm idList := by
    simpa only [index,List.map_map,Function.comp_def,inv,List.map_id_fun] using perm.map (Function.invFun key)
  have distinct : (chosen.map index).Nodup:=order.nodup_iff.mpr idsDistinct
  have origin (a : Observer) (ha : a∈chosen) : key (index a)=a.word := by
    apply Function.invFun_eq
    obtain ⟨i,_,hw⟩:=List.mem_map.mp
      (perm.mem_iff.mp (List.mem_map_of_mem (f:=Observer.word) ha))
    exact ⟨i,hw⟩
  have digit (a : Observer) (ha : a∈chosen) (i : Nat) (hi : i<7) :
      spoke a.word i=spokes (index a) i :=
    (congrArg (fun word=>spoke word i) (origin a ha).symm).trans
      (sevenWord_digit (spokes (index a)) (colors (index a)) i hi)
  have len : chosen.length=5 := by
    simpa only [idList,List.length_map,List.length_finRange] using order.length_eq
  have allValid:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp graph).1).1
  apply no_five_measured_rows M es graph r chosen (fun a=>q (index a))
    (fun a b=>mutual (index a) (index b)) sub len (List.Nodup.of_map _ distinct) ranges
  · intro a ha
    have mem:=sub.subset ha
    obtain ⟨e,inE,ea⟩:=List.mem_map.mp mem
    have actual:=selected_observer_enclosed M e p (q (index a)) r coordinate ranges
      (fun i hi=>by
        have align : spoke e.word i=spokes (index a) i := by
          simpa only [←ea,makeObserver] using digit a ha i hi
        rw [align]; exact colors _ i hi)
      (fun i hi=>by
        have align : spoke e.word i=spokes (index a) i := by
          simpa only [←ea,makeObserver] using digit a ha i hi
        rw [align]; exact seen _ i hi)
      (List.all_eq_true.mp allValid _ (List.mem_map_of_mem inE))
    simpa only [ea] using actual
  · intro a ha b hb ne
    exact pairsMeasured (index a) (index b) (fun e=>ne (List.inj_on_of_nodup_map distinct ha hb e))
  · apply physical_counts_are_checked M index (fun j=>vertices.map (spokes j)) mutual opposite
      chosen idList order _ cap
    intro a ha
    exact List.map_congr_left (fun i hi=>digit a ha i (List.mem_range.mp hi))

end Erdos132.ObserverPatterns
#print axioms Erdos132.ObserverPatterns.excludes_five_actual
