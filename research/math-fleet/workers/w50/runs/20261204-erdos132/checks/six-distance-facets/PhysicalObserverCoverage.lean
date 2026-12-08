import PhysicalObserverWordEncoding
import PhysicalObserverPalette

namespace Erdos132.ObserverPatterns
open Erdos132.RoundedInterval
open Erdos132.ObserverInterval (stride Represents)
open Erdos132.ObserverCharts (Point dist2)

theorem frame_radius_old (M : Model) (i : Nat) (h : i<5) :
    radius (frame M) i=palette M i := by interval_cases i <;> rfl

theorem frame_radius_diameter (M : Model) : radius (frame M) 5=outerRadius M := rfl

/-- Every genuine eighth point gives one of the sparse words in the finite
row table. The mode test, shared diameter, and determining seed are derived
from its seven original measured distances. -/
theorem all_observers_listed (M : Model) (allowed : List Nat) (green : seedCharts M=true)
    (table : rowCoverage M allowed=true) (p : Nat → Point) (w : Point) (r : Nat → ℝ)
    (c : Nat → Nat) (sizes : ∀ i,i<7 → c i<6)
    (coordinate : ∀ i,i<7 → Represents stride (site M i) (p i))
    (ranges : ∀ k,k<6 → Rep stride (radius (frame M) k) (r k))
    (edge : ∀ i,i<7 → dist2 w (p i)=r (c i)) : sevenWord c∈allowed := by
  let F:=frame M
  let old:=fun i=>decide (c i≠5)
  obtain ⟨m,mask⟩:=encoded_predicate old
  have bits (i : Nat) (hi : i<7) : decide (c i=5)=(!bit m.val i) := by
    rw [mask i hi]
    by_cases z : c i=5 <;> simp [old,z]
  have count : (appendColors c 7 0 0 0).2=countFlags (fun i=> !bit m.val i) 7 0 := by
    rw [(append_stats c 7 0 0 0).2,Nat.zero_add]
    apply flags_agree
    intro j _ hj
    exact bits j hj
  obtain ⟨before,masks⟩:=Bool.and_eq_true_iff.mp green
  have controlled:=(Bool.and_eq_true_iff.mp before).2
  have actual (i : Nat) (hi : i<7) : Represents stride (atPoint F i) (p i) := by
    simpa only [F,atPoint,frame,map_vertices _ _ hi] using coordinate i hi
  have pick (S : Seed) (good : S.indices∈F.good) (mem : S∈seedsFor S.indices)
      (a : c S.indices.1=S.colors.1) (b : c S.indices.2.1=S.colors.2.1) (d : c S.indices.2.2=S.colors.2.2)
      (same : S.common=true → S.colors=(5,5,5))
      (mode : S.common=decide (3≤(appendColors c 7 0 0 0).2)) : sevenWord c∈allowed := by
    obtain ⟨hi,hj,hk,away⟩:=good_frame M S.indices good
    exact seed_follows_positions F S allowed p w c r actual ranges sizes edge hi hj hk a b d same away mode
      (List.all_eq_true.mp (List.all_eq_true.mp table S.indices good) S mem)
  by_cases many : 3≤countFlags (fun i=> !bit m.val i) 7 0
  · obtain ⟨t,hit,selected⟩:=List.any_eq_true.mp ((mask_dichotomy m).1 many)
    have smallTest : triples.all (fun z=>decide (z.1<7 ∧ z.2.1<7 ∧ z.2.2<7))=true := by decide
    obtain ⟨ti,tj,tk⟩:t.1<7 ∧ t.2.1<7 ∧ t.2.2<7 := of_decide_eq_true (List.all_eq_true.mp smallTest t hit)
    obtain ⟨ab,d⟩:=Bool.and_eq_true_iff.mp selected
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ab
    have oldA : c t.1=5 := of_decide_eq_true ((bits _ ti).trans a)
    have oldB : c t.2.1=5 := of_decide_eq_true ((bits _ tj).trans b)
    have oldC : c t.2.2=5 := of_decide_eq_true ((bits _ tk).trans d)
    have checked:=List.all_eq_true.mp controlled t hit
    have usableT : usable M t=true := by
      rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2 with u|impossible
      · exact u
      · exact False.elim (ObserverInterval.commonCircle_false (by decide : 0<stride)
          (coordinate _ ti) (coordinate _ tj) (coordinate _ tk) (ranges 5 (by decide))
          ((edge _ ti).trans (congrArg r oldA)) ((edge _ tj).trans (congrArg r oldB))
          ((edge _ tk).trans (congrArg r oldC)) impossible)
    apply pick ⟨t,(5,5,5),true⟩ (List.mem_filter.mpr ⟨hit,usableT⟩) (.head _) oldA oldB oldC
      (by intro; rfl)
    simp only [count,decide_eq_true many]
  · have haveFive := (mask_dichotomy m).2 (Nat.lt_of_not_ge many)
    have mgrade:=List.all_eq_true.mp masks m.val (List.mem_range.mpr m.isLt)
    rcases Bool.or_eq_true_iff.mp mgrade with few|has
    · exact False.elim ((Nat.not_lt_of_ge haveFive) (of_decide_eq_true few))
    · obtain ⟨t,good,sel⟩:=List.any_eq_true.mp has
      obtain ⟨ti,tj,tk,_⟩:=good_frame M t good
      obtain ⟨ab,d⟩:=Bool.and_eq_true_iff.mp sel
      obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ab
      have oldHue (i : Nat) (hi : i<7) (o : bit m.val i=true) : c i<5 := by
        have ne : c i≠5 := of_decide_eq_true ((mask i hi).symm.trans o)
        have upper:=sizes i hi
        omega
      let colors:Triple:=(c t.1,c t.2.1,c t.2.2)
      let S:Seed:=⟨t,colors,false⟩
      have mS : S∈seedsFor t := by
        apply List.mem_cons_of_mem
        apply List.mem_flatMap.mpr
        refine ⟨c t.1,List.mem_range.mpr (oldHue _ ti a),?_⟩
        apply List.mem_flatMap.mpr
        refine ⟨c t.2.1,List.mem_range.mpr (oldHue _ tj b),?_⟩
        exact List.mem_map.mpr ⟨c t.2.2,List.mem_range.mpr (oldHue _ tk d),rfl⟩
      apply pick S good mS rfl rfl rfl (by intro h; cases h)
      simp only [S,count,decide_eq_false many]

end Erdos132.ObserverPatterns
#print axioms Erdos132.ObserverPatterns.all_observers_listed
