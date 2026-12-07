prelude
import CapBalance

namespace Rule30CapPotential
open Rule30BlackWitness (Orbit Law)
open Rule30HorizontalCaps (White)
open Rule30CapDepth (depth LeftCone)
open Rule30CapCounts (total whiteValue)
open Rule30CapBalance (distance Anchored)

private theorem white_zero_iff (x : Orbit) (a : Nat) : White x a 0 0 ↔ x a 0=false := by
  constructor
  · intro h
    exact h 0 (by omega) (by omega)
  · intro h i lo hi
    have same:i=0:=by omega
    rwa [same]

theorem is_white (x : Orbit) (anchor:Anchored x) (a : Nat) :
    x a 0=false ↔ 0<distance x a :=
  (white_zero_iff x a).symm.trans (Rule30CapBalance.distance_spec x anchor a 0)

theorem white_depth_le_one (x : Orbit) (cone:LeftCone x) (a : Nat) (white:x a 0=false) :
    depth x a≤1 := by
  apply Classical.byContradiction
  intro no
  have cap:=(Rule30CapDepth.cap_iff_lt x cone a 1).2 (by omega)
  have hit:=cap.1 0 (by omega) (by omega)
  exact Bool.noConfusion (white.symm.trans hit)

theorem distance_next_le (x : Orbit) (law:Law x) (cone:LeftCone x) (anchor:Anchored x) (a : Nat) :
    distance x (a+1)≤max (distance x a) (depth x a) := by
  have h:=Rule30CapBalance.local_balance x law cone anchor a
  cases ha:x a 0 with
  | false =>
    rw [ha] at h
    have one:=white_depth_le_one x cone a ha
    change distance x (a+1)+1=distance x a+depth x a at h
    omega
  | true =>
    have zero:distance x a=0:=by
      apply Classical.byContradiction
      intro bad
      have white:=(is_white x anchor a).2 (by omega)
      exact Bool.noConfusion (ha.symm.trans white)
    rw [ha,zero] at h
    change distance x (a+1)+0=0+depth x a at h
    omega

theorem distance_of_past (x : Orbit) (law:Law x) (cone:LeftCone x) (anchor:Anchored x)
    (k b n : Nat) (past:∀a,a<n → k*depth x a≤b) : k*distance x n≤b := by
  induction n with
  | zero => change k*0≤b; omega
  | succ n ih =>
    have old:=ih (fun a ha=>past a (by omega))
    have cap:=past n (by omega)
    have bound:=distance_next_le x law cone anchor n
    by_cases le:distance x n≤depth x n
    · rw [Nat.max_eq_right le] at bound
      exact Nat.le_trans (Nat.mul_le_mul_left k bound) cap
    · rw [Nat.max_eq_left (by omega)] at bound
      exact Nat.le_trans (Nat.mul_le_mul_left k bound) old

private theorem stay_white (x : Orbit) (law:Law x) (a j : Nat) (z : Int) (w:White x a z j) :
    x (a+j) z=false := by
  induction j generalizing z with
  | zero => simpa only [Nat.add_zero] using w z (by omega) (by omega)
  | succ j ih =>
    rw [Nat.add_succ,law,
      ih (z-1) (fun i lo hi=>w i (by omega) (by omega)),
      ih z (fun i lo hi=>w i (by omega) (by omega)),
      ih (z+1) (fun i lo hi=>w i (by omega) (by omega))]
    rfl

theorem white_run (x : Orbit) (law:Law x) (anchor:Anchored x) (a j : Nat) (h:j<distance x a) :
    x (a+j) 0=false := stay_white x law a j 0 ((Rule30CapBalance.distance_spec x anchor a j).2 h)

theorem flat_prefix (x : Orbit) (law:Law x) (anchor:Anchored x) (a : Nat) :
    total (fun t=>whiteValue (x t 0)) (a+distance x a)=
       total (fun t=>whiteValue (x t 0)) a+distance x a := by
  have part (j : Nat) (le:j≤distance x a) :
      total (fun t=>whiteValue (x t 0)) (a+j)=total (fun t=>whiteValue (x t 0)) a+j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ,total,ih (by omega),white_run x law anchor a j (by omega)]
      rfl
  exact part _ (Nat.le_refl _)

end Rule30CapPotential
#print axioms Rule30CapPotential.white_depth_le_one
#print axioms Rule30CapPotential.distance_next_le
#print axioms Rule30CapPotential.distance_of_past
#print axioms Rule30CapPotential.white_run
#print axioms Rule30CapPotential.flat_prefix
