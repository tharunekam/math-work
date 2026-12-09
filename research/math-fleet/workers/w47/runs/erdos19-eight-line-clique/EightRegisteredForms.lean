import EightObservedStep
import EightBaseCoverage
import EightBundle

namespace Erdos19.EightSearch
open E19Seven
open EightExtend

def sevenMask (inc : Nat → Nat → Bool) (p : Nat) := promote (signature inc p) 64 (inc 6 p)
def eightMask (inc : Nat → Nat → Bool) (p : Nat) := promote (sevenMask inc p) 128 (inc 7 p)

private theorem seven_bit_table : ∀ n : Fin 64,∀ a : Bool,∀ i : Fin 7,
    (promote n.val 64 a).testBit i.val=(if i.val<6 then n.val.testBit i.val else a) := by decide +kernel

private theorem eight_bit_table : ∀ n : Fin 128,∀ a : Bool,∀ i : Fin 8,
    (promote n.val 128 a).testBit i.val=(if i.val<7 then n.val.testBit i.val else a) := by decide +kernel

theorem sevenMask_range (inc : Nat → Nat → Bool) (p : Nat) : sevenMask inc p<128 := by
  have small:=signature_range inc p
  cases h : inc 6 p <;> simp [sevenMask,promote,h] <;> omega

theorem sevenMask_bit (inc : Nat → Nat → Bool) (p i : Nat) (small : i<7) :
    (sevenMask inc p).testBit i=inc i p := by
  have t:=seven_bit_table ⟨_,signature_range inc p⟩ (inc 6 p) ⟨i,small⟩
  by_cases low : i<6
  · simpa only [sevenMask,if_pos low,signature_bit inc p i low] using t
  · have last : i=6 := by omega
    subst i
    exact t

theorem eightMask_bit (inc : Nat → Nat → Bool) (p i : Nat) (small : i<8) :
    (eightMask inc p).testBit i=inc i p := by
  have t:=eight_bit_table ⟨_,sevenMask_range inc p⟩ (inc 7 p) ⟨i,small⟩
  by_cases low : i<7
  · simpa only [eightMask,if_pos low,sevenMask_bit inc p i low] using t
  · have last : i=7 := by omega
    subst i
    exact t

private theorem intersecting_old_bit (points : List Nat) (inc : Nat → Nat → Bool)
    (n : Nat) (sig : Nat → Nat) (bound : ∀p,sig p<2^n)
    (bits : ∀ p i,i<n → (sig p).testBit i=inc i p)
    (uniq : ∀ i,i<n → ∀ p∈points,∀ q∈points,
      inc i p=true → inc n p=true → inc i q=true → inc n q=true → p=q)
    (p : Nat) (hp : p∈points) (q : Nat) (hq : q∈points) (different : p≠q)
    (op : inc n p=true) (oq : inc n q=true) : sig p &&& sig q=0 := by
  by_contra nz
  obtain ⟨i,both⟩:=Nat.exists_testBit_of_ne_zero nz
  rw [Nat.testBit_and,Bool.and_eq_true] at both
  have low : i<n := by
    by_contra large
    have le : 2^n≤(2:Nat)^i := Nat.pow_le_pow_right (by decide) (by omega)
    have small : sig p<2^i := Nat.lt_of_lt_of_le (bound _) le
    have zero := Nat.testBit_lt_two_pow small
    rw [zero] at both
    cases both.1
  exact different (uniq i low p hp q hq ((bits p i low) ▸ both.1) op ((bits q i low) ▸ both.2) oq)

theorem covered_columns (points : List Nat) (inc : Nat → Nat → Bool)
    (full : ∀ p∈points,∃ i,i<8 ∧ inc i p=true) :
    occupied points (eightMask inc)=points.map (eightMask inc) := by
  unfold occupied
  apply List.filter_eq_self.mpr
  intro m hm
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hm
  obtain ⟨i,small,hit⟩:=full p hp
  have nonzero : eightMask inc p≠0 := by
    intro zero
    have bit := eightMask_bit inc p i small
    rw [zero,hit] at bit
    simpa using bit
  simpa using nonzero

/-- The physical point columns of any full-support linear thirteen-point
eight-row geometry with a labelled six-clique and loss at most 23 occur
in the finite enumerator. No catalog assumption occurs among the inputs. -/
theorem registered_eight_forms (points : List Nat) (inc : Nat → Nat → Bool)
    (distinct : points.Nodup) (thirteen : points.length=13)
    (meet : ∀ i j : Nat,i<j → j<6 → ∃ p∈points,inc i p=true ∧ inc j p=true)
    (linear : ∀ i j : Nat,i<j → j<8 → ∀ x∈points,∀ y∈points,
      inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y)
    (sizes : ∀ i : Fin 8,3≤points.countP (inc i.val) ∧ points.countP (inc i.val)≤5)
    (full : ∀ p∈points,∃ i,i<8 ∧ inc i p=true)
    (budget : ((earlierSizes points inc).map cost).sum+cost (points.countP (inc 6))+
      cost (points.countP (inc 7))≤23) :
    ∃ core counts, (core,counts)∈viableBases ∧ ∃ form∈eightForms core counts,
      form.Perm (points.map (eightMask inc)) := by
  have s7:=sizes ⟨6,by decide⟩
  have s8:=sizes ⟨7,by decide⟩
  obtain ⟨core,counts,coreMem,countsMem,baseBound,reserve,reduced,measured⟩:=
    registered_six_seed points inc (inc 6) (inc 7) distinct thirteen meet
      (fun i j lt hi => linear i j lt (by omega))
      (fun i => sizes ⟨i.val,by have h:=i.isLt; omega⟩) s7 s8 budget
  have viable : (core,counts)∈viableBases := by
    apply List.mem_flatMap.mpr
    exact ⟨core,coreMem,List.mem_filterMap.mpr ⟨counts,countsMem,by simp [baseBound,reserve]⟩⟩
  have lin6 := intersecting_old_bit points inc 6 (signature inc) (signature_range inc)
    (signature_bit inc) (fun i h => linear i 6 h (by decide))
  have lin7 := intersecting_old_bit points inc 7 (sevenMask inc) (sevenMask_range inc)
    (sevenMask_bit inc) (fun i h => linear i 7 h (by decide))
  have size7 : (occupied points (sevenMask inc)).length≤13 := by
    have h:=List.length_filter_le (fun m : Nat => m!=0) (points.map (sevenMask inc))
    simpa only [occupied,List.length_map,thirteen] using h
  have minimum:=last_cost_min _ s8.1 s8.2
  have cap7 : spentCost core counts+cost (points.countP (inc 6))+2≤23 := by omega
  obtain ⟨mid,step7,aligned7⟩:=visit_observed_row 64 (spentCost core counts) false points
    (baseSites core counts) (signature inc) (inc 6) (by decide) distinct reduced lin6
    s7.1 s7.2 size7 cap7 (Or.inl rfl)
  have cover:=covered_columns points inc full
  have size8 : (occupied points (eightMask inc)).length=13 := by
    rw [cover,List.length_map,thirteen]
  obtain ⟨form,step8,aligned8⟩:=visit_observed_row 128
    (spentCost core counts+cost (points.countP (inc 6))) true points mid (sevenMask inc) (inc 7)
    (by decide) distinct aligned7 lin7 s8.1 s8.2 (Nat.le_of_eq size8)
    (by simp only [if_true,Nat.add_zero]; omega) (Or.inr size8)
  refine ⟨core,counts,viable,form,?_,?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨_,step7,List.mem_map.mpr ⟨_,step8,rfl⟩⟩
  · change form.Perm (occupied points (eightMask inc)) at aligned8
    rwa [cover] at aligned8

#print axioms registered_eight_forms
end Erdos19.EightSearch
