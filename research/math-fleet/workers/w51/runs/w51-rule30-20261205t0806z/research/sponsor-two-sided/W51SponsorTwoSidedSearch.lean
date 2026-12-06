import W51SponsorTwoSidedPacked
import W51SponsorSparseSearch

/-! Grow an alternating-center light cone from its center outwards. Each
existing radius-h cone has four extensions. Only the final new center
sample must be evaluated; the earlier samples are fixed by causality. -/
namespace W51.SponsorTwoSidedSearch

open Ruliology.CellularAutomata
open Rule30PeriodTwoWidth13 (wtH wtH_mod wtH_le_total)
open W51.SponsorSparseSearch (width extend)
open W51.SponsorTwoSidedPopulation (Pass local_pass counts)
open W51.SponsorTwoSidedPacked (atCenter atCenter_eq)

def frontier (b : Nat → Bool) (M : Nat) : Nat → List Nat
  | 0 => [0]
  | h+1 => ((frontier b M h).flatMap (extend h)).filter (fun y =>
    decide (wtH (2*(h+1)) y≤M) && (atCenter (b 0) y (h+1) == b (h+1)))

private theorem next_width (h : Nat) : width (h+1)=4*width h := by
  unfold width
  rw [show 2*(h+1)=2+2*h by omega,Nat.pow_add]

private theorem restrict_iff (b : Nat → Bool) (y h : Nat) : Pass b (y%width h) h ↔ Pass b y h := by
  have bits (i : Nat) (small : i<2*h) : (y%width h).testBit i=y.testBit i := by
    simp [width,Nat.testBit_mod_two_pow,small]
  exact ⟨local_pass b _ _ h bits,local_pass b _ _ h (fun i small => (bits i small).symm)⟩

theorem frontier_spec (b : Nat → Bool) (M h y : Nat) :
    y∈frontier b M h ↔ y<width h ∧ Pass b y h ∧ wtH (2*h) y≤M := by
  induction h generalizing y with
  | zero =>
    have start : Pass b y 0 := by
      intro t ht; have e : t=0 := by omega
      subst t; rfl
    simp [frontier,width,wtH,start]
  | succ h ih =>
    have wpos : 0<width h := Nat.two_pow_pos _
    constructor
    · intro alive
      obtain ⟨former,checked⟩ := List.mem_filter.mp alive
      obtain ⟨a,old,added⟩ := List.mem_flatMap.mp former
      obtain ⟨d,hd,y_eq⟩ := List.mem_map.mp added
      obtain ⟨small,earlier,_⟩ := (ih a).mp old
      have digit := List.mem_range.mp hd
      have below : y<width (h+1) := by
        rw [←y_eq,next_width]
        have strict := Nat.add_lt_add_right small (width h*d)
        have bound := Nat.mul_le_mul_left (width h) (show d+1≤4 by omega)
        rw [Nat.mul_add,Nat.mul_one] at bound
        omega
      have low : y%width h=a := by
        rw [←y_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
      have prior := (restrict_iff b y h).mp (by rw [low]; exact earlier)
      obtain ⟨weight,last⟩ := Bool.and_eq_true_iff.mp checked
      refine ⟨below,fun t room => ?_,of_decide_eq_true weight⟩
      by_cases top : t=h+1
      · subst t
        simpa only [atCenter_eq] using (beq_iff_eq.mp last)
      · exact prior t (by omega)
    · rintro ⟨small,pass,weight⟩
      have last : atCenter (b 0) y (h+1)=b (h+1) := (atCenter_eq _ _ _).trans (pass _ (Nat.le_refl _))
      apply List.mem_filter.mpr
      refine ⟨?_,Bool.and_eq_true_iff.mpr ⟨decide_eq_true weight,beq_iff_eq.mpr last⟩⟩
      let a := y%width h
      have prev : Pass b a h := (restrict_iff b y h).mpr fun t ht => pass t (by omega)
      have wt : wtH (2*h) a≤M := by
        rw [show wtH (2*h) a=wtH (2*h) y from wtH_mod y _]
        exact Nat.le_trans (W51.FinitePopulation.monotone counts y _ _ (by omega)) weight
      have old := (ih a).mpr ⟨Nat.mod_lt _ wpos,prev,wt⟩
      apply List.mem_flatMap.mpr
      refine ⟨a,old,List.mem_map.mpr ⟨y/width h,List.mem_range.mpr ?_,Nat.mod_add_div y (width h)⟩⟩
      rw [Nat.div_lt_iff_lt_mul wpos]
      rwa [next_width] at small

theorem cone_floor (b : Nat → Bool) (M h : Nat) (empty : frontier b M h=[]) (y : Nat)
    (pass : Pass b y h) : M<wtH (2*h) y := by
  apply Classical.byContradiction
  intro nope
  have mem := (frontier_spec b M h (y%width h)).mpr ⟨Nat.mod_lt _ (Nat.two_pow_pos _),
    (restrict_iff b y h).mpr pass,by rw [show wtH (2*h) (y%width h)=wtH (2*h) y from wtH_mod y _]; omega⟩
  rw [empty] at mem
  exact List.not_mem_nil mem

theorem finite_test_equivalence (b : Nat → Bool) :
    (¬∃ x : Int → Bool, Rule30PeriodTwoSideways.FinConfig x ∧
      ∀ t, Rule30Realization.evol x t 0=b t) ↔ ∀ M, ∃ h, frontier b M h=[] := by
  constructor
  · intro no M
    obtain ⟨g,limit⟩ := (W51.SponsorTwoSidedPopulation.no_config_iff_population_horizon b).mp no
    let h := W51.FinitePopulation.peak g (M+1)
    refine ⟨h,List.eq_nil_iff_forall_not_mem.mpr fun y live => ?_⟩
    obtain ⟨_,ok,cost⟩ := (frontier_spec b M h y).mp live
    have bad := limit y h ok
    exact Nat.not_lt_of_ge (W51.FinitePopulation.peak_covers g (M+1) _ (by omega)) bad
  · intro every
    apply (W51.SponsorTwoSidedPopulation.no_config_iff_no_seed b).mpr
    intro y all
    obtain ⟨h,empty⟩ := every y
    have floor := cone_floor b y h empty y (all h)
    have ceiling := W51.FinitePopulation.count_le_seed counts y (2*h)
    omega

theorem cq01_iff_empty_frontiers : Rule30PeriodTwoCoupled.CQ01 ↔
    ∀ M, ∃ h, frontier Rule30PeriodTwoCoupled.altCol M h=[] :=
  Rule30PeriodTwoSideways.CQ01_iff_no_finite_alternating.trans (finite_test_equivalence _)

#print axioms frontier_spec
#print axioms cone_floor
#print axioms finite_test_equivalence
#print axioms cq01_iff_empty_frontiers
end W51.SponsorTwoSidedSearch
