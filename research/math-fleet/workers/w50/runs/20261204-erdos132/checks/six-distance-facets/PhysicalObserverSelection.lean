import PhysicalObserverGraphSoundness

namespace Erdos132.ObserverPatterns
open Erdos132.RoundedInterval
open Erdos132.ObserverInterval (stride Represents)
open Erdos132.ObserverCharts (Point dist2)

/-- A set of distinct required labels occurs as an ordered sublist of any
table containing each label, even if that table itself has repetitions. -/
theorem select_by_label {α : Type} (key : α → Nat) (pool : List α) (wanted : List Nat)
    (distinct : wanted.Nodup) (covered : ∀ w∈wanted,w∈pool.map key) :
    ∃ chosen, chosen.Sublist pool ∧ (chosen.map key).Perm wanted := by
  induction pool generalizing wanted with
  | nil =>
    cases wanted with
    | nil => exact ⟨[],.refl _,.refl _⟩
    | cons w ws => exact False.elim (List.not_mem_nil (covered w (.head _)))
  | cons e es ih =>
    by_cases has : key e∈wanted
    · have rest (w : Nat) (h : w∈wanted.erase (key e)) : w∈es.map key := by
        obtain ⟨different,mem⟩:=distinct.mem_erase_iff.mp h
        rcases List.mem_cons.mp (covered w mem) with same|later
        · exact False.elim (different same)
        · exact later
      obtain ⟨chosen,sub,perm⟩:=ih (wanted.erase (key e)) (List.Nodup.erase _ distinct) rest
      exact ⟨e::chosen,sub.cons_cons _,(perm.cons _).trans (List.perm_cons_erase has).symm⟩
    · have rest (w : Nat) (mem : w∈wanted) : w∈es.map key := by
        rcases List.mem_cons.mp (covered w mem) with same|later
        · exact False.elim (has (same ▸ mem))
        · exact later
      obtain ⟨chosen,sub,perm⟩:=ih wanted distinct rest
      exact ⟨chosen,sub.cons _,perm⟩

theorem some_usable (M : Model) (green : seedCharts M=true) : ∃ t,t∈(frame M).good := by
  have masks:=(Bool.and_eq_true_iff.mp green).2
  have allSeven:=List.all_eq_true.mp masks 127 (List.mem_range.mpr (by decide))
  rcases Bool.or_eq_true_iff.mp allSeven with few|some
  · have bad : ¬ (vertices.filter (bit 127)).length<5 := by decide
    exact False.elim (bad (of_decide_eq_true few))
  · obtain ⟨t,h,_⟩:=List.any_eq_true.mp some
    exact ⟨t,h⟩

theorem unequal_points_have_different_words (M : Model) (green : seedCharts M=true)
    (p : Nat → Point) (r : Nat → ℝ) (x y : Point) (different : x≠y)
    (u v : Nat → Nat) (ux : ∀ i,i<7 → u i<6) (vy : ∀ i,i<7 → v i<6)
    (anchors : ∀ i,i<7 → Represents stride (site M i) (p i))
    (xe : ∀ i,i<7 → dist2 x (p i)=r (u i)) (ye : ∀ i,i<7 → dist2 y (p i)=r (v i)) :
    sevenWord u≠sevenWord v := by
  intro eq
  obtain ⟨t,good⟩:=some_usable M green
  apply different
  apply same_row_same_observer M green t good p x y anchors
  intro i hi
  have same : u i=v i := (sevenWord_digit u ux i hi).symm.trans
    ((congrArg (fun w=>spoke w i) eq).trans (sevenWord_digit v vy i hi))
  rw [xe i hi,ye i hi,same]

end Erdos132.ObserverPatterns
#print axioms Erdos132.ObserverPatterns.select_by_label
#print axioms Erdos132.ObserverPatterns.unequal_points_have_different_words
