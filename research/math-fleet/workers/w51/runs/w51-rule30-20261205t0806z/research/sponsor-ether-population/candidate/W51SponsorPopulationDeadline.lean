import W51SponsorGateRecognition
import W51SponsorFixedBudget

/-! Once a budget M has failed at radius H, every possible survivor with
budget M+1 has already placed every one of its black cells inside H.
Later frontiers select from this fixed finite set by direct physical evolution.
The new-site bound permits a search which inserts only black sites. -/
namespace W51.SponsorPopulationDeadline

open Ruliology.CellularAutomata
open Rule30PeriodTwoWidth13 (wtH wtH_mono wtH_le_total wtH_stable)
open W51.SponsorSparseSearch (width)
open W51.SponsorTwoSidedPopulation (Pass local_pass)
open W51.SponsorTwoSidedSearch (frontier frontier_spec cone_floor)

theorem total_count (n z : Nat) (size : z<2^n) : wtH z z≤wtH n z := by
  by_cases small : z≤n
  · exact wtH_mono z small
  · obtain ⟨d,eq⟩ : ∃ d, z=n+d := ⟨z-n,by omega⟩
    have same := wtH_stable (Y:=z) (H:=n) (fun i le =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le size (Nat.pow_le_pow_of_le (by decide) le))) d
    rw [←eq] at same
    omega

theorem all_sites_inside (b : Nat → Bool) (M H z : Nat) (dead : frontier b M H=[])
    (budget : wtH z z≤M+1) (pass : Pass b z H) : z<width H ∧ wtH (2*H) z=M+1 := by
  have floor := cone_floor b M H dead z pass
  have upper := wtH_le_total z H
  have eq := W51.SponsorGateRecognition.saturation z (2*H) (M+1) (by omega) budget
  have short : z<width H := by
    calc
      z = z%2^(2*H) := eq
      _ < width H := Nat.mod_lt _ (Nat.two_pow_pos _)
  exact ⟨short,by omega⟩

theorem later_members (b : Nat → Bool) (M H k z : Nat) (dead : frontier b M H=[]) (later : H≤k) :
    z∈frontier b (M+1) k ↔ z∈frontier b (M+1) H ∧ Pass b z k := by
  constructor
  · intro member
    obtain ⟨size,valid,local_cost⟩ := (frontier_spec _ _ _ _).mp member
    have old : Pass b z H := fun t le => valid t (by omega)
    have budget := Nat.le_trans (total_count (2*k) z size) local_cost
    obtain ⟨short,mass⟩ := all_sites_inside b M H z dead budget old
    exact ⟨(frontier_spec _ _ _ _).mpr ⟨short,old,by omega⟩,valid⟩
  · rintro ⟨prior,valid⟩
    obtain ⟨size,_,cost⟩ := (frontier_spec _ _ _ _).mp prior
    have global_cost := Nat.le_trans (total_count (2*H) z size) cost
    have wider : width H≤width k := Nat.pow_le_pow_of_le (by decide) (show 2*H≤2*k by omega)
    exact (frontier_spec _ _ _ _).mpr
      ⟨Nat.lt_of_lt_of_le size wider,valid,Nat.le_trans (wtH_le_total z k) global_cost⟩

theorem finite_deadline (b : Nat → Bool) (M H k : Nat) (dead : frontier b M H=[]) (later : H≤k) :
    frontier b (M+1) k=[] ↔ ∀ z, z∈frontier b (M+1) H → ¬Pass b z k := by
  constructor
  · intro empty z past ok
    have present := (later_members b M H k z dead later).mpr ⟨past,ok⟩
    rw [empty] at present
    exact List.not_mem_nil present
  · intro gone
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z present
    obtain ⟨past,ok⟩ := (later_members b M H k z dead later).mp present
    exact gone z past ok

theorem new_site_before_failure (b : Nat → Bool) (parent child d : Nat)
    (included : ∀ i, parent.testBit i=true → child.testBit i=true)
    (fails : ¬Pass b parent d) (survives : Pass b child d) :
    ∃ i, i<2*d ∧ parent.testBit i=false ∧ child.testBit i=true := by
  apply Classical.byContradiction
  intro absent
  apply fails
  apply local_pass b child parent d _ survives
  intro i small
  cases childBit : child.testBit i <;> cases parentBit : parent.testBit i
  · rfl
  · have yes := included i parentBit
    rw [childBit] at yes
    contradiction
  · exact False.elim (absent ⟨i,small,parentBit,childBit⟩)
  · rfl

#print axioms total_count
#print axioms all_sites_inside
#print axioms later_members
#print axioms finite_deadline
#print axioms new_site_before_failure
end W51.SponsorPopulationDeadline
