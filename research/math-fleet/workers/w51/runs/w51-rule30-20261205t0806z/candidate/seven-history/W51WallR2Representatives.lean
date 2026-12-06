import W51WallHistoryTwins
import W51SevenHistory

/-! A hypothetical finite counterexample to Hee-San's black-time law
can be replaced, for every chosen horizon, by another finite counterexample
with one of the sub-binary observation histories. The terminal row and
all cells of the initial row beyond the horizon are preserved. -/
namespace W51.WallR2Representatives

open W51.ForcedHalf W51.WallCascadePhysical W51.WallFullFibre
open W51.WallDiagonalPhysical W51.WallDiagonalEntropy W51.WallUniformTwins W51.WallHistoryTwins

def obstruction (w u : Nat → Bool) := ∃ t, w t=true ∧ simulate w u t 0=w (t+1)
def safe (w u : Nat → Bool) := ∀ t, w t=true → simulate w u t 0≠w (t+1)

def permitted (w : Nat → Bool) (k b : Nat) :=
  (List.range k).all (fun t => !(w t && (b.testBit t==w (t+1))))

theorem permitted_iff (w : Nat → Bool) (k b : Nat) :
    permitted w k b=true ↔ ∀ t, t<k → w t=true → b.testBit t≠w (t+1) := by
  have gate (p q r : Bool) : (!(p && (q==r)))=true ↔ (p=true → q≠r) := by
    cases p <;> cases q <;> cases r <;> decide
  constructor
  · intro accepted t ht
    exact (gate _ _ _).mp (List.all_eq_true.mp accepted t (List.mem_range.mpr ht))
  · intro local
    apply List.all_eq_true.mpr
    intro t ht
    exact (gate _ _ _).mpr (local t (List.mem_range.mp ht))

def history (w u : Nat → Bool) (k : Nat) :=
  W51.SevenHistory.pack (fun t => simulate w u t 0) k 0

private theorem value (w u : Nat → Bool) (k t : Nat) (ht : t<k) :
    (history w u k).testBit t=simulate w u t 0 := by
  simpa only [history,Nat.zero_add] using W51.SevenHistory.packed_value (fun t => simulate w u t 0) k 0 t ht

private theorem future (w u v : Nat → Bool) (k : Nat) (agrees : simulate w u k=simulate w v k)
    (d : Nat) : simulate w u (k+d)=simulate w v (k+d) := by
  induction d with
  | zero => exact agrees
  | succ n ih =>
    change W51.ForcedHalf.step (w (k+n)) (simulate w u (k+n))=
      W51.ForcedHalf.step (w (k+n)) (simulate w v (k+n))
    rw [ih]

def screens (w : Nat → Bool) (n : Nat) := exceptions w (permitted w (8+n)) n

theorem screen_size (w : Nat → Bool) (n : Nat) :
    (screens w n).length*32^n≤428552*63^n := small _ _ _

theorem replace (w u : Nat → Bool) (n : Nat) (fin : FiniteRow u) (noHit : safe w u) :
    ∃ v : Nat → Bool, ∃ c∈screens w n,
      let k := 8+n
      FiniteRow v ∧ safe w v ∧ simulate w v k=simulate w u k ∧
      (∀ t, t<k → simulate w v t 0=c.testBit t) ∧ ∀ j, k≤j → u j=v j := by
  let k := 8+n
  let b := history w u k
  let y := simulate w u k
  have size : b<2^k := W51.SevenHistory.packed_bound _ _ _
  have good : permitted w k b=true := by
    apply (permitted_iff _ _ _).mpr
    intro t ht on
    change (history w u k).testBit t≠w (t+1)
    rw [value w u k t ht]
    exact noHit t on
  obtain ⟨c,inBank,_,yes,classes⟩ := represented w (permitted w k) n b size good
  let v := lift w c.testBit k y
  have spec := lift_spec w c.testBit k y
  have original : tower w (simulate w u) 0 0 k=layout w b.testBit k := by
    rw [boundary_stack]
    exact layout_congr _ _ _ _ k (fun _ _ => rfl) (fun t ht => (value w u k t ht).symm)
  have rays (j : Nat) (hj : k≤j) : u j=v j := by
    apply same_rays (simulate_evolves w u) (simulate_evolves w v) k spec.1.symm _ 0 j (by dsimp only [k]; omega) hj
    rw [original,lift_boundary]
    exact classes.symm
  obtain ⟨M,endAt⟩ := fin
  refine ⟨v,c,inBank,⟨M+k,fun j hj => (rays j (by omega)).symm.trans (endAt j (by omega))⟩,?_,spec.1,spec.2,rays⟩
  intro t on
  by_cases early : t<k
  · change simulate w (lift w c.testBit k y) t 0≠w (t+1)
    rw [spec.2 t early]
    exact (permitted_iff w k c).mp yes t early on
  · have later := future w v u k spec.1 (t-k)
    rw [show k+(t-k)=t by omega] at later
    exact fun hit => noHit t on ((congrFun later 0).symm.trans hit)

def ScreenObstruction (w : Nat → Bool) (n : Nat) : Prop :=
  ∀ v : Nat → Bool, FiniteRow v →
    (∃ c∈screens w n, ∀ t, t<8+n → simulate w v t 0=c.testBit t) → obstruction w v

theorem enough (w : Nat → Bool) (n : Nat) (test : ScreenObstruction w n)
    (u : Nat → Bool) (fin : FiniteRow u) : obstruction w u := by
  classical
  apply Classical.byContradiction
  intro none
  have safeU : safe w u := fun t on eq => none ⟨t,on,eq⟩
  obtain ⟨v,c,inside,fv,still,_,code,_⟩ := replace w u n fin safeU
  obtain ⟨t,on,eq⟩ := test v fv ⟨c,inside,code⟩
  exact still t on eq

#print axioms permitted_iff
#print axioms screen_size
#print axioms replace
#print axioms enough
end W51.WallR2Representatives
