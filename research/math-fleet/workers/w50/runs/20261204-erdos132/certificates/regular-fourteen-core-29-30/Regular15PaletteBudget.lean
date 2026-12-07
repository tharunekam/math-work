import Regular15SubsetCoverage
import Regular15PhysicalForcing

namespace Erdos132.RegularFifteenPaletteBudget

open RegularFifteenCoreCounts RegularFifteenCoreCounts.Quartic RegularFifteenPhysicalBanks
open scoped Classical

private def row (i : Fin 12) := (candidates[i.val]?).getD (constant 0)
private theorem candidate_rows : candidates.toFinset=Finset.univ.image row := by decide +kernel

private theorem candidateChecked (i : Fin 12) : testCandidate i.val=true := by
  fin_cases i <;> first | exact candidate_0 | exact candidate_1 | exact candidate_2 |
    exact candidate_3 | exact candidate_4 | exact candidate_5 | exact candidate_6 | exact candidate_7 |
    exact candidate_8 | exact candidate_9 | exact candidate_10 | exact candidate_11

theorem enough_at {c : Quartic} (hc : c∈candidates) {mask : Nat} {flag : Bool}
    (kind : (flag=true ∧ mask∈minimalFour) ∨ (flag=false ∧ mask∈minimalSix)) :
    enough c mask flag=true := by
  have mem := List.mem_toFinset.mpr hc
  rw [candidate_rows] at mem
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
  have tested := candidateChecked i
  unfold testCandidate at tested
  have firstTwo := Bool.and_eq_true.mp (Bool.and_eq_true.mp tested).1
  rcases kind with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact List.all_eq_true.mp firstTwo.1 mask h
  · exact List.all_eq_true.mp firstTwo.2 mask h

private def addOne (ys : List Quartic) (x : Quartic) : List Quartic :=
  if ys.any (fun y => decide (x=y)) then ys else x::ys

private theorem fold_ok {D : Finset ℂ} (xs ys : List Quartic)
    (inside : ∀w∈xs,evalCode w∈D) (acc : ∀w∈ys,evalCode w∈D) (nd : ys.Nodup) :
    (xs.foldl addOne ys).Nodup ∧ ∀w∈xs.foldl addOne ys,evalCode w∈D := by
  induction xs generalizing ys with
  | nil => exact ⟨nd,acc⟩
  | cons x xs ih =>
    have tail : ∀w∈xs,evalCode w∈D := fun w h => inside w (List.mem_cons_of_mem _ h)
    by_cases present : x∈ys
    · have eq : addOne ys x=ys := by
        have yes : ys.any (fun y => decide (x=y))=true := List.any_eq_true.mpr ⟨x,present,by simp⟩
        simp [addOne,yes]
      simpa only [List.foldl_cons,eq] using ih ys tail acc nd
    · have eq : addOne ys x=x::ys := by
        have no : ys.any (fun y => decide (x=y))=false := by
          apply Bool.eq_false_iff.mpr
          intro h
          obtain ⟨y,hy,e⟩ := List.any_eq_true.mp h
          exact present ((of_decide_eq_true e).symm ▸ hy)
        simp [addOne,no]
      have acc' : ∀w∈x::ys,evalCode w∈D := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl|h
        · exact inside _ (List.mem_cons_self ..)
        · exact acc _ h
      simpa only [List.foldl_cons,eq] using ih (x::ys) tail acc' (List.nodup_cons.mpr ⟨present,nd⟩)

/-- Concrete tested palette sizes transfer to the cardinality of a physical
palette through nonzero quartic norms and the actual labels of every row. -/
theorem contradiction {D : Finset ℂ} (cap : D.card≤14) {c : Quartic} (hc : c∈candidates)
    (mask : Nat) (flag : Bool)
    (kind : (flag=true ∧ mask∈minimalFour) ∨ (flag=false ∧ mask∈minimalSix))
    (internal : ∀w∈old,evalCode w∈D)
    (cross : ∀w∈traces,evalCode (sub (add (constant 1) (sq c)) (mul c w))∈D)
    (secondary : ∀w∈oldOffsets mask,evalCode (mul (sq c) w)∈D)
    (center : flag=true → evalCode (constant 1)∈D ∧ evalCode (sq c)∈D) : False := by
  classical
  let p := palette c mask flag
  have check := Bool.and_eq_true.mp (enough_at hc kind)
  have plen : 15≤p.length := of_decide_eq_true check.1
  let rows := old ++ traces.map (fun w => sub (add (constant 1) (sq c)) (mul c w)) ++
    (oldOffsets mask).map (mul (sq c)) ++ (if flag then [constant 1,sq c] else [])
  have sound : ∀w∈rows,evalCode w∈D := by
    intro w hw
    change w∈(_++_++_++_) at hw
    rcases List.mem_append.mp hw with prev|cent
    · rcases List.mem_append.mp prev with prev|sec
      · rcases List.mem_append.mp prev with oldW|sp
        · exact internal w oldW
        · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp sp
          exact cross v hv
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp sec
        exact secondary v hv
    · cases flag with
      | false => simp at cent
      | true =>
        have two := center rfl
        simp only [ite_true,Bool.true_eq, List.mem_cons,List.not_mem_nil,or_false] at cent
        rcases cent with rfl|rfl
        · exact two.1
        · exact two.2
  have status := fold_ok rows [] sound (by simp) (by simp)
  change p.Nodup ∧ ∀w∈p,evalCode w∈D at status
  have ambient : p.toFinset.image evalCode⊆D := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    exact status.2 w (List.mem_toFinset.mp hw)
  have inj : Set.InjOn evalCode (↑p.toFinset : Set Quartic) := by
    intro x hx y hy e
    exact separated_injective theta_quartic p check.2 hx hy (Complex.ofReal_injective e)
  have bound := (Finset.card_le_card ambient).trans cap
  rw [Finset.card_image_of_injOn inj,List.toFinset_card_of_nodup status.1] at bound
  omega

#print axioms enough_at
#print axioms contradiction

end Erdos132.RegularFifteenPaletteBudget
