import W51SponsorGE2

/-! An executable, complete population-bounded search for the sponsor's
GE2 question. Each live 2m-bit seed has four extensions. A finite empty
level certifies exclusion of every infinite trace in that population class. -/
namespace W51.SponsorSparseSearch

open Ruliology.CellularAutomata.Rule30PeriodTwoWidth13
open W51.FinitePopulation (peak peak_covers)

theorem boolean_iff (m y : Nat) (positive : 0<m) : ge2B m y=true ↔ GE2 (tr y) m := by
  refine ⟨?_,ge2B_true_of_GE2 positive⟩
  intro h
  unfold ge2B gvalidB e2runB at h
  simp only [Bool.and_eq_true_iff,List.all_eq_true,Bool.not_eq_true'] at h
  refine ⟨⟨fun _ => h.1.1.1,fun j hj => h.1.1.2 j (List.mem_range.mpr hj),
    fun j hj => h.1.2 j (List.mem_range.mpr (by omega))⟩,?_⟩
  exact fun j hj => h.2 j (List.mem_range.mpr hj)

def width (m : Nat) := 2^(2*m)

private theorem pos_width (m : Nat) : 0<width m := Nat.two_pow_pos _
private theorem next_width (m : Nat) : width (m+1)=4*width m := by
  unfold width
  rw [show 2*(m+1)=2+2*m by omega,Nat.pow_add]

def extend (m y : Nat) := (List.range 4).map (fun digit => y+width m*digit)

def frontier (M : Nat) : Nat → List Nat
  | 0 => [0]
  | m+1 => ((frontier M m).flatMap (extend m)).filter (fun y =>
      ge2B (m+1) y && decide (wtH (2*(m+1)) y≤M))

private theorem zero_horizon (y : Nat) : GE2 (tr y) 0 :=
  ⟨⟨fun h => by omega,fun j h => by omega,fun j h => by omega⟩,fun j h => by omega⟩

private theorem restrict_seed (y m : Nat) (valid : GE2 (tr y) m) :
    GE2 (tr (y % width m)) m :=
  prefixDet_GE2 _ _ _ (fun j hj => (tr_mod y (2*m) j hj).symm) valid

private theorem shrink (y m : Nat) (valid : GE2 (tr y) (m+1)) : GE2 (tr y) m := by
  cases m with
  | zero => exact zero_horizon _
  | succ j => exact ge2_mono (by omega) (by omega) valid

private theorem weight_mono (y a b : Nat) (ab : a≤b) : wtH a y≤wtH b y := by
  induction b with
  | zero =>
    have eq : a=0 := by omega
    simpa only [eq] using Nat.le_refl (wtH 0 y)
  | succ b ih =>
    by_cases endAt : a=b+1
    · exact endAt ▸ Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (by rw [wtH]; omega)

theorem frontier_spec (M m y : Nat) :
    y∈frontier M m ↔ y<width m ∧ GE2 (tr y) m ∧ wtH (2*m) y≤M := by
  induction m generalizing y with
  | zero =>
    have z := zero_horizon y
    simp [frontier,width,wtH,z]
  | succ m ih =>
    constructor
    · intro hy
      obtain ⟨prior,tests⟩ := List.mem_filter.mp hy
      obtain ⟨a,ha,code⟩ := List.mem_flatMap.mp prior
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp code
      have low := (ih a).mp ha
      have digit := List.mem_range.mp hd
      have bound : a+width m*d<4*width m := by
        have strict := Nat.add_lt_add_right low.1 (width m*d)
        have monotone := Nat.mul_le_mul_left (width m) (show d+1≤4 by omega)
        rw [Nat.mul_add,Nat.mul_one] at monotone
        omega
      have both := Bool.and_eq_true_iff.mp tests
      exact ⟨by simpa only [next_width] using bound,(boolean_iff _ _ (by omega)).mp both.1,of_decide_eq_true both.2⟩
    · rintro ⟨size,valid,weight⟩
      apply List.mem_filter.mpr
      refine ⟨?_,Bool.and_eq_true_iff.mpr ⟨(boolean_iff _ _ (by omega)).mpr valid,decide_eq_true weight⟩⟩
      let a := y % width m
      have small : a<width m := Nat.mod_lt _ (pos_width _)
      have oldwt : wtH (2*m) a=wtH (2*m) y := wtH_mod y _
      have hbase := (ih a).mpr ⟨small,restrict_seed y m (shrink y m valid),by
        rw [oldwt]; exact Nat.le_trans (weight_mono _ _ _ (by omega)) weight⟩
      apply List.mem_flatMap.mpr
      refine ⟨a,hbase,List.mem_map.mpr ⟨y/width m,List.mem_range.mpr ?_,?_⟩⟩
      · rw [Nat.div_lt_iff_lt_mul (pos_width _)]
        rwa [next_width] at size
      · exact Nat.mod_add_div y (width m)

theorem escape_of_empty (M m y : Nat) (empty : frontier M m=[]) (pop : wtH y y≤M) :
    ¬GE2 (tr y) m := by
  intro valid
  have low := (frontier_spec M m (y%width m)).mpr ⟨Nat.mod_lt _ (pos_width _),restrict_seed y m valid,by
    rw [show wtH (2*m) (y%width m)=wtH (2*m) y from wtH_mod _ _]
    exact Nat.le_trans (wtH_le_total y m) pop⟩
  rw [empty] at low
  exact List.not_mem_nil low

theorem no_seed_iff_empty_frontiers : NoSeedGE2 ↔ ∀ M, ∃ m, frontier M m=[] := by
  constructor
  · intro no M
    obtain ⟨g,upper⟩ := W51.SponsorGE2.no_seed_iff_horizon_fun.mp no
    let h := peak g (M+1)
    refine ⟨h,?_⟩
    cases e : frontier M h with
    | nil => rfl
    | cons y ys =>
      have mem : y∈frontier M h := by simp [e]
      have ok := (frontier_spec M h y).mp mem
      have hi := upper y h ok.2.1
      have cover := peak_covers g (M+1) (wtH (2*h) y) (by omega)
      change _ ≤ h at cover
      omega
  · intro fronts y forever
    obtain ⟨m,empty⟩ := fronts (wtH y y)
    exact escape_of_empty _ m y empty (Nat.le_refl _) (forever m)

theorem empty_after (M h : Nat) (empty : frontier M h=[]) (m : Nat) (late : h≤m) :
    frontier M m=[] := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le late
  clear late
  induction d with
  | zero => exact empty
  | succ d ih =>
    rw [show h+(d+1)=(h+d)+1 by omega,frontier,ih]
    rfl

theorem floor_at_or_after (M h : Nat) (empty : frontier M h=[]) (m y : Nat)
    (late : h≤m) (valid : GE2 (tr y) m) : M<wtH (2*m) y := by
  apply Classical.byContradiction
  intro no
  let b := y % width m
  have wt : wtH (2*m) b=wtH (2*m) y := wtH_mod _ _
  have hp := (frontier_spec M m b).mpr
    ⟨Nat.mod_lt _ (pos_width _),restrict_seed y m valid,by rw [wt]; omega⟩
  rw [empty_after M h empty m late] at hp
  exact List.not_mem_nil hp

theorem sharp_horizon (M h y : Nat) (empty : frontier M (h+1)=[]) (room : y<width h)
    (valid : GE2 (tr y) h) (wt : wtH (2*h) y≤M) (m : Nat) :
    frontier M m=[] ↔ h<m := by
  constructor
  · intro killed
    apply Classical.byContradiction
    intro early
    have witness := (frontier_spec M h y).mpr ⟨room,valid,wt⟩
    rw [empty_after M m killed h (by omega)] at witness
    exact List.not_mem_nil witness
  · intro late
    exact empty_after _ _ empty _ (by omega)

#print axioms empty_after
#print axioms floor_at_or_after
#print axioms sharp_horizon

#print axioms boolean_iff
#print axioms frontier_spec
#print axioms escape_of_empty
#print axioms no_seed_iff_empty_frontiers
end W51.SponsorSparseSearch
